/-
Sets in which every map of a compact Hausdorff space is null-homotopic.
-/
import Canon.Lemmas.HomotopyGroup.Basic
import Mathlib.Topology.UrysohnsLemma

/-!
# Sets without homotopy seen by compact spaces

A set is *compactly null* when it is nonempty and every continuous map into it of a compact
Hausdorff space is null-homotopic in it.  The union of two open such sets whose intersection is
again one is compactly null: a map is first made constant on a middle band inside the
intersection, then each side is contracted, and what is left factors through an interval.  A
space of this kind is simply connected and all its homotopy groups vanish.

* `IsCompactlyNull.of_contractibleSpace`, `IsCompactlyNull.of_homeomorph`,
  `IsCompactlyNull.image`: examples and transport.
* `IsCompactlyNull.exists_homotopy`: a null-homotopy that is uniform on a set where the map is
  constant.
* `IsCompactlyNull.union`: two open sets.
* `IsCompactlyNull.univ_of_isCompact`: exhaustion.
* `IsCompactlyNull.pathConnectedSpace`, `IsCompactlyNull.simplyConnectedSpace`,
  `IsCompactlyNull.subsingleton_homotopyGroup`: consequences.
-/

open Set Topology
open scoped unitInterval

universe u v

variable {X : Type u} [TopologicalSpace X]

/-- Every continuous map of a compact Hausdorff space into the nonempty set `S` is null-homotopic
in `S`. -/
def IsCompactlyNull (S : Set X) : Prop :=
  S.Nonempty ∧ ∀ (K : Type) [TopologicalSpace K] [CompactSpace K] [T2Space K] (h : C(K, S)),
    h.Nullhomotopic

namespace IsCompactlyNull

/-- A contractible set is compactly null. -/
theorem of_contractibleSpace {S : Set X} [ContractibleSpace S] : IsCompactlyNull S :=
  ⟨nonempty_coe_sort.1 inferInstance, fun _ _ _ _ h => (id_nullhomotopic S).comp_left h⟩

/-- A set homeomorphic to a compactly null one is compactly null. -/
theorem of_homeomorph {Y : Type v} [TopologicalSpace Y] {S : Set X} {T : Set Y} (e : S ≃ₜ T)
    (hS : IsCompactlyNull S) : IsCompactlyNull T := by
  refine ⟨?_, fun K _ _ _ h => ?_⟩
  · obtain ⟨x, hx⟩ := hS.1
    exact ⟨e ⟨x, hx⟩, (e ⟨x, hx⟩).2⟩
  · have hh : h = (e : C(S, T)).comp ((e.symm : C(T, S)).comp h) := by
      ext k
      simp
    rw [hh]
    exact (hS.2 K _).comp_right _

/-- The image of a compactly null set under an embedding is compactly null. -/
theorem image {Y : Type v} [TopologicalSpace Y] {S : Set X} {e : X → Y} (he : IsEmbedding e)
    (hS : IsCompactlyNull S) : IsCompactlyNull (e '' S) :=
  hS.of_homeomorph ((he.comp IsEmbedding.subtypeVal).toHomeomorph.trans
    (Homeomorph.setCongr (by rw [range_comp, Subtype.range_coe])))

/-- A map that is constant on a closed set `A` is contracted by a homotopy that is the same at all
points of `A`. -/
theorem exists_homotopy {S : Set X} (hS : IsCompactlyNull S) {K : Type} [TopologicalSpace K]
    [CompactSpace K] [T2Space K] (g : C(K, S)) {A : Set K} (hA : IsClosed A) {c : S}
    (hg : ∀ x ∈ A, g x = c) :
    ∃ (H : C(I × K, S)) (p : C(I, S)), (∀ x, H (0, x) = g x) ∧ (∀ x, H (1, x) = p 1) ∧
      p 0 = c ∧ ∀ s, ∀ x ∈ A, H (s, x) = p s := by
  -- `K` with `A` and one more point collapsed to a point, inside a cube
  let J := {h : C(K ⊕ Unit, I) // (∀ x ∈ A, h (.inl x) = 0) ∧ h (.inr ()) = 0}
  let e : C(K ⊕ Unit, J → I) := ⟨fun z h => h.1 z, continuous_pi fun h => h.1.continuous⟩
  let Q := range e
  have : CompactSpace Q := isCompact_iff_compactSpace.1 (isCompact_range e.continuous)
  let q : C(K ⊕ Unit, Q) := ⟨rangeFactorization e, e.continuous.subtype_mk _⟩
  have hq : IsQuotientMap q :=
    q.continuous.isClosedMap.isQuotientMap q.continuous rangeFactorization_surjective
  let G : C(K ⊕ Unit, S) := ⟨Sum.elim g fun _ => c, g.continuous.sumElim continuous_const⟩
  let A' : Set (K ⊕ Unit) := insert (.inr ()) (Sum.inl '' A)
  have hA' : IsClosed A' := by
    rw [show A' = {.inr ()} ∪ Sum.inl '' A from insert_eq _ _]
    exact isClosed_singleton.union (isClosedMap_inl _ hA)
  have hGA : ∀ z ∈ A', G z = c := by
    rintro z (rfl | ⟨x, hx, rfl⟩)
    · rfl
    · exact hg x hx
  have hsep : ∀ {z w : K ⊕ Unit}, z ∉ A' → z ≠ w → e z ≠ e w := by
    intro z w hz hzw he
    obtain ⟨h, h0, h1, hI⟩ := exists_continuous_zero_one_of_isClosed
      (hA'.union (isClosed_singleton (x := w))) (isClosed_singleton (x := z))
      (by simp [hz, hzw])
    let h' : C(K ⊕ Unit, I) := ⟨fun y => ⟨h y, hI y⟩, h.continuous.subtype_mk _⟩
    have hh : ∀ y ∈ A' ∪ {w}, h' y = 0 := fun y hy => Subtype.ext (h0 hy)
    have := congrFun he ⟨h', fun x hx => hh _ (.inl (.inr ⟨x, hx, rfl⟩)), hh _ (.inl (.inl rfl))⟩
    have hc : h z = h w := congrArg Subtype.val this
    rw [h1 (mem_singleton z), h0 (Or.inr (mem_singleton w))] at hc
    exact one_ne_zero hc
  have hf : Function.FactorsThrough G q := by
    intro z w hzw
    have he : e z = e w := congrArg Subtype.val hzw
    by_cases hz : z ∈ A'
    · by_cases hw : w ∈ A'
      · rw [hGA z hz, hGA w hw]
      · by_contra hne
        exact hsep hw (fun h => hne (h ▸ rfl)) he.symm
    · by_contra hne
      exact hsep hz (fun h => hne (h ▸ rfl)) he
  obtain ⟨a, ⟨L⟩⟩ := hS.2 Q (hq.lift G hf)
  let H : C(I × K, S) := ⟨fun t => L (t.1, q (.inl t.2)), by fun_prop⟩
  let p : C(I, S) := ⟨fun s => L (s, q (.inr ())), by fun_prop⟩
  have hlift : ∀ z, hq.lift G hf (q z) = G z := DFunLike.congr_fun (hq.lift_comp G hf)
  refine ⟨H, p, fun x => (L.apply_zero _).trans (hlift (.inl x)),
    fun x => (L.apply_one (q (.inl x))).trans (L.apply_one (q (.inr ()))).symm,
    (L.apply_zero _).trans (hlift (.inr ())), fun s x hx => ?_⟩
  have hqx : q (.inl x) = q (.inr ()) :=
    Subtype.ext (funext fun h => (h.2.1 x hx).trans h.2.2.symm)
  exact congrArg (fun z => L (s, z)) hqx

/-- Two maps on closed sets that cover the space and agree on the overlap glue. -/
private theorem exists_glue {Z : Type*} [TopologicalSpace Z] {Y : Type*} [TopologicalSpace Y]
    {P Q : Set Z} (hP : IsClosed P) (hQ : IsClosed Q) (hPQ : P ∪ Q = univ) (a b : Z → Y)
    (ha : ContinuousOn a P) (hb : ContinuousOn b Q) (hab : ∀ z ∈ P, z ∈ Q → a z = b z) :
    ∃ g : C(Z, Y), (∀ z ∈ P, g z = a z) ∧ ∀ z ∈ Q, g z = b z := by
  classical
  have h1 : ∀ z ∈ Q, P.piecewise a b z = b z := fun z hz => by
    by_cases hz' : z ∈ P
    · rw [piecewise_eq_of_mem _ _ _ hz', hab z hz' hz]
    · rw [piecewise_eq_of_notMem _ _ _ hz']
  refine ⟨⟨P.piecewise a b, continuousOn_univ.1 ?_⟩, fun z hz => piecewise_eq_of_mem _ _ _ hz, h1⟩
  rw [← hPQ]
  exact (ha.congr (piecewise_eqOn P a b)).union_of_isClosed (hb.congr h1) hP hQ

/-- A union of two open compactly null sets with compactly null intersection is compactly
null. -/
theorem union {U V : Set X} (hUo : IsOpen U) (hVo : IsOpen V) (hU : IsCompactlyNull U)
    (hV : IsCompactlyNull V) (hUV : IsCompactlyNull (U ∩ V)) : IsCompactlyNull (U ∪ V) := by
  refine ⟨hU.1.mono subset_union_left, fun K _ _ _ f => ?_⟩
  let F : C(K, X) := ⟨fun x => f x, by fun_prop⟩
  obtain ⟨φ, hφ0, hφ1, hφI⟩ := exists_continuous_zero_one_of_isClosed
    (hVo.preimage F.continuous).isClosed_compl (hUo.preimage F.continuous).isClosed_compl
    (disjoint_left.2 fun x hx hx' => (f x).2.elim hx' hx)
  have hleft : ∀ x, φ x < 1 → (f x : X) ∈ U := fun x hx => by
    by_contra h
    exact absurd (hφ1 h) hx.ne
  have hright : ∀ x, 0 < φ x → (f x : X) ∈ V := fun x hx => by
    by_contra h
    exact absurd (hφ0 h) hx.ne'
  -- on the middle band, move the map to a point of the intersection
  let M : Set K := {x | φ x ∈ Icc (1 / 4 : ℝ) (3 / 4)}
  have hM : IsClosed M := isClosed_Icc.preimage φ.continuous
  have : CompactSpace M := isCompact_iff_compactSpace.1 hM.isCompact
  let fM : C(M, ↥(U ∩ V)) :=
    ⟨fun x => ⟨f x, hleft x (by linarith [x.2.2]), hright x (by linarith [x.2.1])⟩, by fun_prop⟩
  obtain ⟨c, ⟨L⟩⟩ := hUV.2 M fM
  let r : ℝ → I := fun s => projIcc 0 1 zero_le_one (8 * min (s - 1 / 4) (3 / 4 - s))
  have hr : Continuous r := continuous_projIcc.comp (by fun_prop)
  let ι : C(↥(U ∩ V), ↥(U ∪ V)) := ⟨fun y => ⟨y, Or.inl y.2.1⟩, by fun_prop⟩
  obtain ⟨Φ, hΦM, hΦN⟩ := exists_glue (P := {z : I × K | z.2 ∈ M})
    (Q := {z : I × K | φ z.2 ≤ 1 / 4 ∨ 3 / 4 ≤ φ z.2}) (hM.preimage continuous_snd)
    ((isClosed_le (φ.continuous.comp continuous_snd) continuous_const).union
      (isClosed_le continuous_const (φ.continuous.comp continuous_snd)))
    (eq_univ_of_forall fun z => by
      simp only [M, mem_union, mem_ofPred_eq, mem_Icc]
      grind)
    (fun z => if h : z.2 ∈ M then ι (L (z.1 * r (φ z.2), ⟨z.2, h⟩)) else f z.2) (fun z => f z.2)
    (by
      rw [continuousOn_iff_continuous_domRestrict]
      have : Continuous fun z : {z : I × K | z.2 ∈ M} =>
          ι (L (z.1.1 * r (φ z.1.2), ⟨z.1.2, z.2⟩)) :=
        ι.continuous.comp (L.continuous.comp
          (((continuous_fst.comp continuous_subtype_val).mul (hr.comp (φ.continuous.comp
            (continuous_snd.comp continuous_subtype_val)))).prodMk
            ((continuous_snd.comp continuous_subtype_val).subtype_mk _)))
      refine this.congr fun z => ?_
      simp only [Set.domRestrict_apply]
      rw [dif_pos (show z.1.2 ∈ M from z.2)])
    (by fun_prop)
    (by
      intro z hz hz'
      rw [dif_pos (show z.2 ∈ M from hz)]
      have h0 : r (φ z.2) = 0 := by
        refine projIcc_of_le_left _ ?_
        simp only [M, mem_ofPred_eq, mem_Icc] at hz hz'
        rcases hz' with h | h
        · linarith [min_le_left (φ z.2 - 1 / 4) (3 / 4 - φ z.2)]
        · linarith [min_le_right (φ z.2 - 1 / 4) (3 / 4 - φ z.2)]
      rw [h0, mul_zero, L.apply_zero]
      rfl)
  let f₁ : C(K, ↥(U ∪ V)) := ⟨fun x => Φ (1, x), by fun_prop⟩
  have hf₁ : f.Homotopic f₁ := by
    refine ⟨⟨Φ, fun x => ?_, fun x => rfl⟩⟩
    change Φ (0, x) = f x
    by_cases h : x ∈ M
    · rw [hΦM _ (by exact h), dif_pos (by exact h), zero_mul, L.apply_zero]
      rfl
    · exact hΦN _ (by simp only [M, mem_ofPred_eq, mem_Icc] at h ⊢; grind)
  have hband : ∀ x, φ x ∈ Icc (3 / 8 : ℝ) (5 / 8) → f₁ x = ι c := by
    intro x hx
    have h : x ∈ M := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    change Φ (1, x) = _
    rw [hΦM _ (by exact h), dif_pos (by exact h), one_mul]
    have h1 : r (φ x) = 1 :=
      projIcc_of_right_le _ (by
        have : (1 / 8 : ℝ) ≤ min (φ x - 1 / 4) (3 / 4 - φ x) :=
          le_min (by linarith [hx.1]) (by linarith [hx.2])
        linarith)
    rw [h1, L.apply_one]
    rfl
  have hsideU : ∀ x, φ x ≤ 3 / 4 → (f₁ x : X) ∈ U := by
    intro x hx
    by_cases h : x ∈ M
    · simp only [f₁, ContinuousMap.coe_mk]
      rw [hΦM _ (by exact h), dif_pos (by exact h)]
      exact (L _).2.1
    · simp only [f₁, ContinuousMap.coe_mk]
      rw [hΦN _ (by simp only [M, mem_ofPred_eq, mem_Icc] at h ⊢; grind)]
      exact hleft x (by linarith)
  have hsideV : ∀ x, 1 / 4 ≤ φ x → (f₁ x : X) ∈ V := by
    intro x hx
    by_cases h : x ∈ M
    · simp only [f₁, ContinuousMap.coe_mk]
      rw [hΦM _ (by exact h), dif_pos (by exact h)]
      exact (L _).2.2
    · simp only [f₁, ContinuousMap.coe_mk]
      rw [hΦN _ (by simp only [M, mem_ofPred_eq, mem_Icc] at h ⊢; grind)]
      exact hright x (by linarith)
  -- contract the two sides
  let cu : U := ⟨c, c.2.1⟩
  let cv : V := ⟨c, c.2.2⟩
  obtain ⟨gU, hgU, hgU'⟩ := exists_glue (P := {x | φ x ≤ 1 / 2}) (Q := {x | 1 / 2 ≤ φ x})
    (isClosed_le φ.continuous continuous_const) (isClosed_le continuous_const φ.continuous)
    (eq_univ_of_forall fun x => le_total (φ x) (1 / 2))
    (fun x => if h : φ x ≤ 3 / 4 then ⟨f₁ x, hsideU x h⟩ else cu) (fun _ => cu)
    (by
      rw [continuousOn_iff_continuous_domRestrict]
      have : Continuous fun x : {x | φ x ≤ 1 / 2} =>
          (⟨f₁ x, hsideU x (by linarith [show φ x.1 ≤ 1 / 2 from x.2])⟩ : U) := by fun_prop
      exact this.congr fun x => by
        simp only [Set.domRestrict_apply]
        rw [dif_pos (show φ x.1 ≤ 3 / 4 by linarith [show φ x.1 ≤ 1 / 2 from x.2])])
    continuousOn_const
    (fun x hx hx' => by
      simp only [mem_ofPred_eq] at hx hx'
      rw [dif_pos (by linarith)]
      exact Subtype.ext
        (congrArg (fun y : ↥(U ∪ V) => (y : X)) (hband x ⟨by linarith, by linarith⟩)))
  obtain ⟨gV, hgV, hgV'⟩ := exists_glue (P := {x | 1 / 2 ≤ φ x}) (Q := {x | φ x ≤ 1 / 2})
    (isClosed_le continuous_const φ.continuous) (isClosed_le φ.continuous continuous_const)
    (eq_univ_of_forall fun x => le_total (1 / 2) (φ x))
    (fun x => if h : 1 / 4 ≤ φ x then ⟨f₁ x, hsideV x h⟩ else cv) (fun _ => cv)
    (by
      rw [continuousOn_iff_continuous_domRestrict]
      have : Continuous fun x : {x | 1 / 2 ≤ φ x} =>
          (⟨f₁ x, hsideV x (by linarith [show 1 / 2 ≤ φ x.1 from x.2])⟩ : V) := by fun_prop
      exact this.congr fun x => by
        simp only [Set.domRestrict_apply]
        rw [dif_pos (show 1 / 4 ≤ φ x.1 by linarith [show 1 / 2 ≤ φ x.1 from x.2])])
    continuousOn_const
    (fun x hx hx' => by
      simp only [mem_ofPred_eq] at hx hx'
      rw [dif_pos (by linarith)]
      exact Subtype.ext
        (congrArg (fun y : ↥(U ∪ V) => (y : X)) (hband x ⟨by linarith, by linarith⟩)))
  have hbandU : ∀ x ∈ {x | (3 / 8 : ℝ) ≤ φ x}, gU x = cu := by
    intro x hx
    rcases le_total (φ x) (1 / 2) with h | h
    · rw [hgU x h, dif_pos (by linarith)]
      exact Subtype.ext
        (congrArg (fun y : ↥(U ∪ V) => (y : X)) (hband x ⟨hx, by linarith⟩))
    · exact hgU' x h
  have hbandV : ∀ x ∈ {x | φ x ≤ (5 / 8 : ℝ)}, gV x = cv := by
    intro x hx
    rcases le_total (1 / 2) (φ x) with h | h
    · rw [hgV x h, dif_pos (by linarith)]
      exact Subtype.ext
        (congrArg (fun y : ↥(U ∪ V) => (y : X)) (hband x ⟨by linarith, hx⟩))
    · exact hgV' x h
  obtain ⟨HU, pU, hU0, hU1, hpU, hUA⟩ :=
    hU.exists_homotopy gU (isClosed_le continuous_const φ.continuous) hbandU
  obtain ⟨HV, pV, hV0, hV1, hpV, hVA⟩ :=
    hV.exists_homotopy gV (isClosed_le φ.continuous continuous_const) hbandV
  let ιU : C(U, ↥(U ∪ V)) := ⟨fun y => ⟨y, Or.inl y.2⟩, by fun_prop⟩
  let ιV : C(V, ↥(U ∪ V)) := ⟨fun y => ⟨y, Or.inr y.2⟩, by fun_prop⟩
  let lo : ℝ → I := fun s => projIcc 0 1 zero_le_one (8 * (1 / 2 - s))
  let hi : ℝ → I := fun s => projIcc 0 1 zero_le_one (8 * (s - 1 / 2))
  have hlo : Continuous lo := continuous_projIcc.comp (by fun_prop)
  have hhi : Continuous hi := continuous_projIcc.comp (by fun_prop)
  have hlo0 : lo (1 / 2) = 0 := projIcc_of_le_left _ (by norm_num)
  have hhi0 : hi (1 / 2) = 0 := projIcc_of_le_left _ (by norm_num)
  have hseam : ιU cu = ιV cv := rfl
  obtain ⟨Ψ, hΨU, hΨV⟩ := exists_glue (P := {z : I × K | φ z.2 ≤ 1 / 2})
    (Q := {z : I × K | 1 / 2 ≤ φ z.2})
    (isClosed_le (φ.continuous.comp continuous_snd) continuous_const)
    (isClosed_le continuous_const (φ.continuous.comp continuous_snd))
    (eq_univ_of_forall fun z => le_total (φ z.2) (1 / 2))
    (fun z => ιU (HU (z.1 * lo (φ z.2), z.2))) (fun z => ιV (HV (z.1 * hi (φ z.2), z.2)))
    (by fun_prop) (by fun_prop)
    (fun z hz hz' => by
      have h : φ z.2 = 1 / 2 := le_antisymm hz hz'
      have h1 : (3 / 8 : ℝ) ≤ φ z.2 := by rw [h]; norm_num
      have h2 : φ z.2 ≤ (5 / 8 : ℝ) := by rw [h]; norm_num
      rw [h, hlo0, hhi0, mul_zero, hU0, hV0, hbandU _ h1, hbandV _ h2, hseam])
  obtain ⟨P, hPU, hPV⟩ := exists_glue (P := Iic (1 / 2 : ℝ)) (Q := Ici (1 / 2 : ℝ)) isClosed_Iic
    isClosed_Ici Iic_union_Ici (fun s => ιU (pU (lo s))) (fun s => ιV (pV (hi s))) (by fun_prop)
    (by fun_prop)
    (fun s hs hs' => by
      rw [le_antisymm (mem_Iic.1 hs) (mem_Ici.1 hs'), hlo0, hhi0, hpU, hpV, hseam])
  let f₂ : C(K, ↥(U ∪ V)) := P.comp φ
  have hf₂ : f₁.Homotopic f₂ := by
    refine ⟨⟨Ψ, fun x => ?_, fun x => ?_⟩⟩
    · rcases le_total (φ x) (1 / 2) with h | h
      · change Ψ (0, x) = f₁ x
        rw [hΨU _ h, zero_mul, hU0, hgU x h, dif_pos (by linarith)]
        rfl
      · change Ψ (0, x) = f₁ x
        rw [hΨV _ h, zero_mul, hV0, hgV x h, dif_pos (by linarith)]
        rfl
    · rcases le_total (φ x) (1 / 2) with h | h
      · change Ψ (1, x) = P (φ x)
        rw [hΨU _ h, hPU _ h, one_mul]
        rcases le_total (3 / 8) (φ x) with h' | h'
        · rw [hUA _ x h']
        · have h1 : lo (φ x) = 1 := projIcc_of_right_le _ (by linarith)
          rw [h1, hU1]
      · change Ψ (1, x) = P (φ x)
        rw [hΨV _ h, hPV _ h, one_mul]
        rcases le_total (φ x) (5 / 8) with h' | h'
        · rw [hVA _ x h']
        · have h1 : hi (φ x) = 1 := projIcc_of_right_le _ (by linarith)
          rw [h1, hV1]
  obtain ⟨y, hy⟩ : f₂.Nullhomotopic := ((id_nullhomotopic ℝ).comp_right P).comp_left φ
  exact ⟨y, (hf₁.trans hf₂).trans hy⟩

/-- A nonempty space is compactly null when each of its compact subsets lies in such a subset. -/
theorem univ_of_isCompact [Nonempty X]
    (h : ∀ C : Set X, IsCompact C → ∃ S, C ⊆ S ∧ IsCompactlyNull S) :
    IsCompactlyNull (univ : Set X) := by
  refine ⟨univ_nonempty, fun K _ _ _ f => ?_⟩
  obtain ⟨S, hCS, hS⟩ := h (range fun x => (f x : X)) (isCompact_range (by fun_prop))
  let g : C(K, S) := ⟨fun x => ⟨f x, hCS ⟨x, rfl⟩⟩, by fun_prop⟩
  exact (hS.2 K g).comp_right ⟨fun y => (⟨(y : X), trivial⟩ : (univ : Set X)), by fun_prop⟩

/-- A compactly null space is path connected. -/
theorem pathConnectedSpace (h : IsCompactlyNull (univ : Set X)) : PathConnectedSpace X := by
  refine ⟨⟨h.1.some⟩, fun x y => ?_⟩
  let g : C(Bool, (univ : Set X)) :=
    ⟨fun b => ⟨cond b x y, trivial⟩, continuous_of_discreteTopology⟩
  obtain ⟨z, ⟨L⟩⟩ := h.2 Bool g
  have hj : ∀ b, Joined (cond b x y) (z : X) := fun b =>
    ⟨{ toFun := fun s => (L (s, b) : X)
       continuous_toFun := by fun_prop
       source' := congrArg Subtype.val (L.apply_zero b)
       target' := congrArg Subtype.val (L.apply_one b) }⟩
  exact (hj true).trans (hj false).symm

/-- All homotopy groups of positive dimension of a compactly null space vanish. -/
theorem subsingleton_homotopyGroup (h : IsCompactlyNull (univ : Set X)) {n : ℕ} [NeZero n]
    (x : X) : Subsingleton (π_ n X x) := by
  have : Nonempty (Fin n) := ⟨0⟩
  rw [HomotopyGroup.subsingleton_iff]
  intro g
  have hcl : IsClosed (Cube.boundary (Fin n)) := by
    have : Cube.boundary (Fin n) =
        ⋃ i, (fun y : I^(Fin n) => y i) ⁻¹' ({0, 1} : Set I) := by
      ext y
      simp [Cube.boundary]
    rw [this]
    exact isClosed_iUnion_of_finite fun i => (Set.toFinite _).isClosed.preimage (continuous_apply i)
  obtain ⟨H, p, h0, h1, -, hA⟩ := h.exists_homotopy (c := ⟨x, trivial⟩)
    (⟨fun y => ⟨g y, trivial⟩, g.1.continuous.subtype_mk _⟩ : C(I^(Fin n), (univ : Set X))) hcl
    fun y hy => Subtype.ext (g.2 y hy)
  refine GenLoop.homotopic_const_of_homotopy g
    (c := (p 1 : X))
    { toFun := fun z => (H z : X)
      continuous_toFun := by fun_prop
      map_zero_left := fun y => congrArg Subtype.val (h0 y)
      map_one_left := fun y => congrArg Subtype.val (h1 y) }
    fun s t ht t' ht' => congrArg Subtype.val ((hA s t ht).trans (hA s t' ht').symm)

/-- A compactly null space is simply connected. -/
theorem simplyConnectedSpace (h : IsCompactlyNull (univ : Set X)) : SimplyConnectedSpace X := by
  refine simply_connected_iff_loops_nullhomotopic.2 ⟨h.pathConnectedSpace, fun x γ => ?_⟩
  have hs := h.subsingleton_homotopyGroup (n := 1) x
  have : Subsingleton (Path.Homotopic.Quotient x x) :=
    (HomotopyGroup.pi1EquivFundamentalGroup.trans
      (Equiv.refl (FundamentalGroup X x))).symm.subsingleton
  exact Path.Homotopic.Quotient.eq.1 (Subsingleton.elim _ _)

end IsCompactlyNull
