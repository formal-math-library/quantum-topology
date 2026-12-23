/-
Two fibrations with a common tube about a regular fibre are isotopic, from their vertical annuli.
-/
import Canon.Bridge.Proofs.Manifold3.SeifertIsotopy.Large.Setting
import Canon.Lemmas.Manifold3.SeifertFibred.Basic
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Relation
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.Linarith

/-!
# Uniqueness outside a common tube

Let two fibrations have a common tube about a regular fibre. The frame of a torus system of the
second is moved until it meets that of the first in levels that are fibres of the first. In each
solid torus of the first system an isotopy relative to the boundary makes the annuli between these
levels vertical, so every level is then a fibre of both fibrations, and on each solid torus of the
second system they differ by an isotopy relative to the boundary.

## Main results

* `Manifold3.SeifertIsotopy.exists_isIsotopicToIdRel_forall_eqOn`
* `Manifold3.SeifertIsotopy.isotopicTo_of_isLevelPosition`
-/

open Set Function Topology Metric
open scoped unitInterval

noncomputable section

namespace Manifold3.SeifertIsotopy

open NormalSurfaces.AnnulusCut (IsBand)

variable {M : Type} [TopologicalSpace M] {S S' : SeifertFibration M}

/-- A homeomorphism isotopic to the identity relative to a set is isotopic to it. -/
theorem isotopicThrough_of_isIsotopicToIdRel {A : Set M} {f : M ≃ₜ M}
    (h : Canon.IsIsotopicToIdRel A f) : Homeomorph.IsotopicThrough ⊤ f 1 := by
  obtain ⟨F, hF, h0, h1, -⟩ := h
  exact (isotopicThrough_of_areIsotopic (f := Homeomorph.refl M)
    ⟨F, hF, fun x => by simpa using h0 x, h1⟩).symm

/-- A homeomorphism isotopic to the identity relative to a set keeps its points. -/
theorem apply_of_isIsotopicToIdRel {A : Set M} {f : M ≃ₜ M}
    (h : Canon.IsIsotopicToIdRel A f) {x : M} (hx : x ∈ A) : f x = x := by
  obtain ⟨F, -, -, h1, hA⟩ := h
  exact (Prod.ext_iff.1 ((h1 x).symm.trans (hA 1 x hx))).2

/-- A homeomorphism that fixes the outside of a part of a set carries the set into itself. -/
theorem apply_mem_of_eqOn_compl {U W : Set M} (hUW : U ⊆ W) {f : M ≃ₜ M}
    (h : ∀ x ∉ U, f x = x) {x : M} (hx : x ∈ W) : f x ∈ W := by
  by_contra hfx
  exact hfx (by rwa [f.injective (h (f x) fun hU => hfx (hUW hU))])

/-- Isotopies supported in parts of finitely many sets, each missing the other sets, combine. -/
theorem exists_isIsotopicToIdRel_forall_eqOn {ι : Type*} (s : Finset ι) (U W : ι → Set M)
    (g : ι → M ≃ₜ M) (hUW : ∀ i, U i ⊆ W i) (hdis : Pairwise fun i j => Disjoint (U i) (W j))
    (hg : ∀ i ∈ s, Canon.IsIsotopicToIdRel (U i)ᶜ (g i)) :
    ∃ G : M ≃ₜ M, Canon.IsIsotopicToIdRel (⋃ i ∈ s, U i)ᶜ G ∧ ∀ i ∈ s, EqOn G (g i) (W i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨Homeomorph.refl M, Canon.isIsotopicToIdRel_refl _, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨G, hG, hGs⟩ := ih fun i hi => hg i (Finset.mem_insert_of_mem hi)
    have hga := hg a (Finset.mem_insert_self a s)
    refine ⟨G.trans (g a), (hG.mono (compl_subset_compl.2 ?_)).trans
      (hga.mono (compl_subset_compl.2 ?_)), fun i hi x hx => ?_⟩
    · exact biUnion_subset_biUnion_left fun i hi => Finset.mem_insert_of_mem hi
    · exact subset_biUnion_of_mem (Finset.mem_insert_self a s)
    rw [Homeomorph.trans_apply]
    obtain rfl | hi := Finset.mem_insert.1 hi
    · rw [apply_of_isIsotopicToIdRel hG fun hU => ?_]
      obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 hU
      exact disjoint_left.1 (hdis (ne_of_mem_of_not_mem hj ha)) hxj hx
    · rw [hGs i hi hx]
      refine apply_of_isIsotopicToIdRel hga fun hU => disjoint_left.1
        (hdis (ne_of_mem_of_not_mem hi ha).symm) hU ?_
      exact apply_mem_of_eqOn_compl (hUW i)
        (fun y hy => apply_of_isIsotopicToIdRel (hg i (Finset.mem_insert_of_mem hi)) hy) hx

/-- The open part of a tube lies in it. -/
theorem openPart_subset_range (V : S.FibredTube) : V.openPart ⊆ range V.toFun :=
  image_subset_range _ _

/-- Common tubes have the fibres of both fibrations. -/
theorem IsCommonTube.rel_iff {T : S.FibredTube} {T' : S'.FibredTube} (hc : IsCommonTube T T')
    {x : M} (hx : x ∈ range T.toFun) (y : M) : S.fibres x y ↔ S'.fibres x y := by
  obtain ⟨a, rfl⟩ := hx
  have key : ∀ b, S.fibres (T.toFun a) (T.toFun b) ↔ S'.fibres (T.toFun a) (T.toFun b) := fun b =>
    by
      have h := T'.comap_fibres
      rw [hc.p_eq, hc.α_eq, ← T.comap_fibres, hc.toFun_eq] at h
      exact (Setoid.ext_iff.1 h a b).symm
  constructor <;> intro h
  · obtain ⟨b, rfl⟩ := T.mem_range_of_rel _ _ h (mem_range_self a)
    exact (key b).1 h
  · obtain ⟨b, rfl⟩ := hc.toFun_eq ▸ T'.mem_range_of_rel _ _ h (hc.toFun_eq ▸ mem_range_self a)
    exact (key b).2 h

/-- Points of the segments of two neighbouring intervals agree at their common end alone. -/
theorem eq_succ_of_between_eq {n : ℕ} {t : Fin (n + 2) → I} (ht : StrictMono t)
    {k k' : Fin (n + 1)} (hkk : k < k') {s s' : I}
    (h : between (t k.castSucc) (t k.succ) s = between (t k'.castSucc) (t k'.succ) s') :
    (k' : ℕ) = k + 1 := by
  by_contra hne
  have hlt : t k.succ < t k'.castSucc := ht (by
    simp only [Fin.lt_def, Fin.val_succ, Fin.val_castSucc]
    omega)
  have h1 : between (t k.castSucc) (t k.succ) s ≤ t k.succ := by
    have := mul_nonneg (sub_nonneg.2 s.2.2)
      (sub_nonneg.2 (show (t k.castSucc : ℝ) ≤ t k.succ from ht.monotone k.castSucc_le_succ))
    show (1 - (s : ℝ)) * _ + s * _ ≤ _
    linarith
  have h2 : t k'.castSucc ≤ between (t k'.castSucc) (t k'.succ) s' := by
    have := mul_nonneg s'.2.1
      (sub_nonneg.2 (show (t k'.castSucc : ℝ) ≤ t k'.succ from ht.monotone k'.castSucc_le_succ))
    show _ ≤ (1 - (s' : ℝ)) * _ + s' * _
    linarith
  exact (hlt.trans_le h2).not_ge (h ▸ h1)

/-- Every point of the interval is on one of the segments of a division. -/
theorem exists_between_eq {n : ℕ} {t : Fin (n + 2) → I} (ht : StrictMono t) (h0 : t 0 = 0)
    (h1 : t (Fin.last _) = 1) (u : I) :
    ∃ (k : Fin (n + 1)) (s : I), between (t k.castSucc) (t k.succ) s = u := by
  classical
  have hne : (Finset.univ.filter fun k : Fin (n + 1) => t k.castSucc ≤ u).Nonempty :=
    ⟨0, by simp [h0]⟩
  set k := (Finset.univ.filter fun k : Fin (n + 1) => t k.castSucc ≤ u).max' hne
  have hk : t k.castSucc ≤ u := (Finset.mem_filter.1 (Finset.max'_mem _ hne)).2
  have hk' : u ≤ t k.succ := by
    by_cases hl : (k : ℕ) = n
    · rw [show k.succ = Fin.last _ from Fin.ext (by simp [hl]), h1]
      exact unitInterval.le_one'
    · by_contra hu
      have hlt : (k : ℕ) + 1 < n + 1 := by omega
      have := Finset.le_max' (Finset.univ.filter fun k : Fin (n + 1) => t k.castSucc ≤ u)
        ⟨k + 1, hlt⟩ (Finset.mem_filter.2 ⟨Finset.mem_univ _, le_of_not_ge hu⟩)
      exact absurd (Fin.le_def.1 this) (Nat.not_succ_le_self _)
  have hd : (0 : ℝ) < t k.succ - t k.castSucc := sub_pos.2 (ht k.castSucc_lt_succ)
  refine ⟨k, ⟨((u : ℝ) - t k.castSucc) / (t k.succ - t k.castSucc),
    div_nonneg (sub_nonneg.2 hk) hd.le,
    (div_le_one hd).2 (sub_le_sub_right (Subtype.coe_le_coe.2 hk') _)⟩, Subtype.ext ?_⟩
  show (1 - _ / _) * (t k.castSucc : ℝ) + _ / _ * (t k.succ : ℝ) = u
  field_simp
  ring

/-- A homeomorphism carries a class of a setoid onto a class exactly when it preserves the
relation at its points. -/
theorem rel_iff_of_image_mem_classes {r r' : Setoid M} {f : M ≃ₜ M} {L : Set M}
    (hL : L ∈ r'.classes) (hfL : f '' L ∈ r.classes) {x : M} (hx : x ∈ L) (y : M) :
    r' x y ↔ r (f x) (f y) := by
  obtain ⟨a, rfl⟩ := hL
  obtain ⟨b, hb⟩ := hfL
  have hmem : ∀ z, r' z a ↔ r (f z) b := fun z => by
    rw [show r (f z) b ↔ f z ∈ f '' {w | r' w a} by rw [hb]; rfl, f.injective.mem_set_image]
    rfl
  have hx' := (hmem x).1 hx
  exact ⟨fun h => r.trans hx' (r.symm ((hmem y).1 (r'.trans (r'.symm h) hx))),
    fun h => r'.trans hx (r'.symm ((hmem y).2 (r.trans (r.symm h) hx')))⟩

variable {T : S.FibredTube} {T' : S'.FibredTube}

/-- **Uniqueness outside a common tube.** A level position of the frames, verticality of annuli
in solid tori and rigidity of solid tori make two fibrations with a common tube isotopic. -/
theorem isotopicTo_of_isLevelPosition
    (hannuli : ∀ (V : S.FibredTube) (ι : Type) [Finite ι]
      (c : ι → (Circle × I) × ℝ → range V.toFun), (∀ k, IsBand (c k)) →
      (Pairwise fun k l => Disjoint (range fun a => c k (a, 0)) (range fun a => c l (a, 0))) →
      (∀ k (t : I), t = 0 ∨ t = 1 → (range fun z => (c k ((z, t), 0) : M)) ∈ S.fibres.classes) →
      ∃ g : M ≃ₜ M, Canon.IsIsotopicToIdRel V.openPartᶜ g ∧
        ∀ k t, (range fun z => g (c k ((z, t), 0))) ∈ S.fibres.classes)
    (hrigid : ∀ (W : S'.FibredTube) (S₁ : SeifertFibration M),
      (∀ x ∈ range W.toFun \ W.openPart, ∀ y, S'.fibres x y ↔ S₁.fibres x y) →
      ∃ g : M ≃ₜ M, Canon.IsIsotopicToIdRel W.openPartᶜ g ∧
        ∀ x ∈ range W.toFun, ∀ y, S'.fibres x y ↔ S₁.fibres (g x) (g y))
    (hc : IsCommonTube T T') (A : TorusSystem S' T') (B : TorusSystem S T) {h : M ≃ₜ M}
    (hh : Canon.IsIsotopicToIdRel (range T.toFun) h) (hlev : IsLevelPosition A B h) :
    S'.IsotopicTo S := by
  classical
  choose n t ht ht0 ht1 hfib j c hband hmid hne using hlev
  have hsub : ∀ (B' : Fin B.pieces), (B.piece B').openPart ⊆ range (B.piece B').toFun :=
    fun B' => openPart_subset_range _
  have hinj : ∀ i i' a a', (A.band i (a, 0) : M) = A.band i' (a', 0) → i = i' ∧ a = a' :=
    fun i i' a a' e => by
      obtain rfl : i = i' := by
        by_contra hii
        exact disjoint_left.1 (A.disjoint_band hii) (mem_range_self (a, (0 : ℝ)))
          ⟨_, (Subtype.ext e).symm⟩
      exact ⟨rfl, (Prod.ext_iff.1 ((A.isBand_band i).isOpenEmbedding.injective
        (Subtype.ext e))).1⟩
  -- the annuli in each solid torus of `B` become vertical
  have hpiece : ∀ l, ∃ g : M ≃ₜ M, Canon.IsIsotopicToIdRel (B.piece l).openPartᶜ g ∧
      ∀ i k (hj : j i k = l) (u : I),
        (range fun z => g (h (A.band i ((z, between (t i k.castSucc) (t i k.succ) u), 0)))) ∈
          S.fibres.classes := fun l => by
    obtain ⟨g, hg, hgc⟩ := hannuli (B.piece l) {q : Σ i, Fin (n i + 1) // j q.1 q.2 = l}
      (fun q x => ⟨c q.1.1 q.1.2 x, (congrArg (fun l => range (B.piece l).toFun) q.2).subset
        (c q.1.1 q.1.2 x).2⟩)
      (by rintro ⟨⟨i, k⟩, rfl⟩; exact hband i k)
      (by
        rintro ⟨⟨i, k⟩, rfl⟩ ⟨⟨i', k'⟩, hk'⟩ hkk
        rw [disjoint_left]
        rintro _ ⟨⟨z, u⟩, rfl⟩ ⟨⟨z', u'⟩, e⟩
        have e' := congrArg Subtype.val e
        simp only [hmid] at e'
        obtain ⟨rfl, ea⟩ := hinj _ _ _ _ (h.injective e')
        have ek := (Prod.ext_iff.1 ea).2
        rcases lt_trichotomy k k' with hlt | rfl | hlt
        · have hn := eq_succ_of_between_eq (ht i') hlt ek.symm
          refine hne i' ⟨k, by omega⟩ ?_
          rw [show (⟨(k : ℕ), by omega⟩ : Fin (n i')).castSucc = k from Fin.ext rfl,
            show (⟨(k : ℕ), by omega⟩ : Fin (n i')).succ = k' from Fin.ext hn.symm]
          exact hk'.symm
        · exact hkk rfl
        · have hn := eq_succ_of_between_eq (ht i') hlt ek
          refine hne i' ⟨k', by omega⟩ ?_
          rw [show (⟨(k' : ℕ), by omega⟩ : Fin (n i')).castSucc = k' from Fin.ext rfl,
            show (⟨(k' : ℕ), by omega⟩ : Fin (n i')).succ = k from Fin.ext hn.symm]
          exact hk')
      (by
        rintro ⟨⟨i, k⟩, rfl⟩ u hu
        simp only [hmid]
        have hb : ∀ a b : I, between a b u = if u = 0 then a else b := fun a b => by
          rcases hu with rfl | rfl <;> exact Subtype.ext (by simp [between])
        have := hfib i (if u = 0 then k.castSucc else k.succ)
        rw [TorusSystem.level, ← range_comp] at this
        convert this using 4 with z
        rw [hb]
        split <;> rfl)
    refine ⟨g, hg, fun i k hj u => ?_⟩
    subst hj
    simpa only [hmid] using hgc ⟨⟨i, k⟩, rfl⟩ u
  choose g hg hgfib using hpiece
  have hdisB : Pairwise fun l l' =>
      Disjoint (B.piece l).openPart (range (B.piece l').toFun) := fun l l' hll =>
    disjoint_left.2 fun x hx hx' => B.openPart_subset l hx (Or.inr
      (B.inter_subset hll ⟨hsub l hx, hx'⟩))
  obtain ⟨G, hG, hGeq⟩ := exists_isIsotopicToIdRel_forall_eqOn Finset.univ
    (fun l => (B.piece l).openPart) _ g hsub hdisB fun l _ => hg l
  set H : M ≃ₜ M := h.trans G
  have hlevel : ∀ i u, H '' A.level i u ∈ S.fibres.classes := fun i u => by
    obtain ⟨k, s, rfl⟩ := exists_between_eq (ht i) (ht0 i) (ht1 i) u
    rw [TorusSystem.level, ← range_comp]
    convert hgfib (j i k) i k rfl s using 3 with z
    show G (h _) = _
    exact hGeq _ (Finset.mem_univ _) (hmid i k z s ▸ (c i k ((z, s), 0)).2)
  have hGT : ∀ x ∈ range T.toFun, H x = x := fun x hx => by
    show G (h x) = x
    rw [apply_of_isIsotopicToIdRel hh hx]
    refine apply_of_isIsotopicToIdRel hG fun hU => ?_
    obtain ⟨l, -, hl⟩ := mem_iUnion₂.1 hU
    exact B.openPart_subset l hl (Or.inl hx)
  have hTout : ∀ {f : M ≃ₜ M}, (∀ x ∈ range T.toFun, f x = x) →
      ∀ x ∈ range T.toFun, ∀ y, S'.fibres x y ↔ S.fibres (f x) (f y) := fun {f} hf x hx y => by
    rw [hf x hx, hc.rel_iff hx]
    constructor <;> intro hxy
    · have := T'.mem_range_of_rel _ _ hxy (hc.toFun_eq ▸ hx)
      rwa [hf y (hc.toFun_eq ▸ this)]
    · have hy : f y ∈ range T.toFun := T.mem_range_of_rel _ _ ((hc.rel_iff hx _).2 hxy) hx
      rw [f.injective (hf _ hy)] at hy
      rwa [hf y hy] at hxy
  -- each solid torus of `A` is rigid
  have hsolid : ∀ l, ∃ k : M ≃ₜ M, Canon.IsIsotopicToIdRel (A.piece l).openPartᶜ k ∧
      ∀ x ∈ range (A.piece l).toFun, ∀ y,
        S'.fibres x y ↔ (S.map H.symm).fibres (k x) (k y) := fun l => by
    refine hrigid _ _ fun x hx y => ?_
    rcases A.frontier_subset l hx with hx | hx
    · exact hTout hGT x (hc.toFun_eq ▸ hx) y
    · obtain ⟨i, ⟨z, u⟩, rfl⟩ := mem_iUnion.1 hx
      exact rel_iff_of_image_mem_classes (A.fibre_band i u 0) (hlevel i u) (mem_range_self z) y
  choose k hk hkfib using hsolid
  have hdisA : Pairwise fun l l' =>
      Disjoint (A.piece l).openPart (range (A.piece l').toFun) := fun l l' hll =>
    disjoint_left.2 fun x hx hx' => A.openPart_subset l hx (Or.inr
      (A.inter_subset hll ⟨openPart_subset_range _ hx, hx'⟩))
  obtain ⟨K, hK, hKeq⟩ := exists_isIsotopicToIdRel_forall_eqOn Finset.univ
    (fun l => (A.piece l).openPart) _ k (fun l => openPart_subset_range _) hdisA fun l _ => hk l
  have hKT : ∀ x ∈ range T.toFun, H (K x) = x := fun x hx => by
    rw [apply_of_isIsotopicToIdRel hK fun hU => ?_, hGT x hx]
    obtain ⟨l, -, hl⟩ := mem_iUnion₂.1 hU
    exact A.openPart_subset l hl (Or.inl (hc.toFun_eq ▸ hx))
  refine SeifertFibration.isotopicTo_of_isotopicThrough (f := H * K) ?_ fun x y => ?_
  · simpa [H, show h.trans G = G * h from rfl] using ((isotopicThrough_of_isIsotopicToIdRel hG).mul
      (isotopicThrough_of_isIsotopicToIdRel hh)).mul (isotopicThrough_of_isIsotopicToIdRel hK)
  by_cases hx : x ∈ range T.toFun
  · exact hTout (f := K.trans H) hKT x hx y
  obtain ⟨l, hl⟩ := mem_iUnion.1 (A.cover fun h' =>
    hx (hc.toFun_eq ▸ openPart_subset_range _ h'))
  have hKl : ∀ {z}, z ∈ range (A.piece l).toFun → K z = k l z := fun hz =>
    hKeq l (Finset.mem_univ l) hz
  show _ ↔ (S.map H.symm).fibres (K x) (K y)
  rw [hKl hl, ← (k l).apply_symm_apply (K y), ← hkfib l x hl]
  constructor <;> intro hxy
  · rwa [hKl ((A.piece l).mem_range_of_rel _ _ hxy hl), (k l).symm_apply_apply]
  · have hz := (A.piece l).mem_range_of_rel _ _ hxy hl
    rwa [← K.injective ((hKl hz).trans ((k l).apply_symm_apply (K y)))]

end Manifold3.SeifertIsotopy
