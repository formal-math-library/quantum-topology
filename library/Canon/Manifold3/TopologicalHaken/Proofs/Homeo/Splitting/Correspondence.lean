/-
Isomorphic groups with rigid splittings have isomorphic trees.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Splitting.Basic

/-!
# Uniqueness of rigid splittings

An isomorphism of two groups with rigid splittings that matches the torsion free subgroups carries
the stabiliser of a rigid vertex to a subgroup that fixes one rigid vertex of the other tree.
This gives an equivariant bijection of rigid vertices, which keeps neighbours, as these are known
from the stabilisers, and adjacency, as neighbours are adjacent when nothing exchanges them.  So
it extends to the small vertices, to an isomorphism of the trees.

## Main results

* `LowDimensionalTopology.Splitting.IsRigidSplitting.exists_equivariant_equiv`.
-/

open SimpleGraph MulAction

namespace LowDimensionalTopology.Splitting

universe u

variable {O O' : Type u} [Group O] [Group O'] {V V' : Type} [MulAction O V] [MulAction O' V']
  {T : SimpleGraph V} {T' : SimpleGraph V'} {P : Subgroup O} {P' : Subgroup O'}
  {small : Set V} {small' : Set V'} {fibre : V → O} {fibre' : V' → O'}

/-- The vertex `w` is fixed by the image of the stabiliser in `P` of the vertex `v`. -/
def IsImageVertex (P : Subgroup O) (e : O ≃* O') (v : V) (w : V') : Prop :=
  ∀ g ∈ P, g • v = v → e g • w = w

namespace IsRigidSplitting

variable (h : IsRigidSplitting P T small fibre) (h' : IsRigidSplitting P' T' small' fibre')
  (e : O ≃* O') (he : ∀ g, g ∈ P ↔ e g ∈ P')
include h

/-- Only a vertex itself is fixed by its rigid stabiliser. -/
theorem eq_of_forall_fixed {v w : V} (hv : v ∉ small)
    (hw : ∀ g ∈ P, g • v = v → g • w = w) : w = v := by
  let f : ↥(stabilizer O v ⊓ P) →* ↥P := Subgroup.inclusion inf_le_right
  let _ := MulAction.compHom V f
  exact (h.isAcylindrical.comp f (Subgroup.inclusion_injective _)).eq_of_fixed (h.rigid v hv).1
    (fun g => hw g g.2.2 g.2.1) fun g => g.2.1

include h' he

/-- The image of a rigid vertex exists. -/
theorem exists_imageVertex {v : V} (hv : v ∉ small) :
    ∃ w, w ∉ small' ∧ IsImageVertex P e v w := by
  let f : ↥(stabilizer O v ⊓ P) →* ↥P' :=
    (e.toMonoidHom.comp (stabilizer O v ⊓ P).subtype).codRestrict P' fun g => (he g).1 g.2.2
  have hf : Function.Injective f := fun g k hgk =>
    Subtype.ext (e.injective (congrArg Subtype.val hgk))
  let _ := MulAction.compHom V' f
  obtain ⟨w, hw⟩ := (h.rigid v hv).2 V' T' (h'.isAcylindrical.comp f hf)
  refine ⟨w, fun hs => ?_, fun g hg hgv => hw ⟨g, hgv, hg⟩⟩
  obtain ⟨a, b, hab⟩ := (h.rigid v hv).1
  refine hab (hf ?_)
  simp only [map_mul]
  exact Subtype.ext (h'.small_squares w hs _ (f a).2 _ (f b).2 (hw a) (hw b)).eq

omit h' in
/-- The image of the image is the vertex itself. -/
theorem eq_of_imageVertex {v u : V} {w : V'} (hv : v ∉ small)
    (hvw : IsImageVertex P e v w) (hwu : IsImageVertex P' e.symm w u) : u = v :=
  h.eq_of_forall_fixed hv fun g hg hgv => by
    simpa using hwu (e g) ((he g).1 hg) (hvw g hg hgv)

/-- The image vertex is unique among all vertices. -/
theorem imageVertex_unique {v : V} {w w' : V'} (hv : v ∉ small)
    (hw : IsImageVertex P e v w) (hw' : IsImageVertex P e v w') : w = w' := by
  let f : ↥(stabilizer O v ⊓ P) →* ↥P' :=
    (e.toMonoidHom.comp (stabilizer O v ⊓ P).subtype).codRestrict P' fun g => (he g).1 g.2.2
  have hf : Function.Injective f := fun g k hgk =>
    Subtype.ext (e.injective (congrArg Subtype.val hgk))
  let _ := MulAction.compHom V' f
  exact (h'.isAcylindrical.comp f hf).eq_of_fixed (h.rigid v hv).1
    (fun g => hw g g.2.2 g.2.1) fun g => hw' g g.2.2 g.2.1

/-- The stabiliser in `P` of a rigid vertex goes onto that of its image. -/
theorem smul_eq_of_map {v : V} {w : V'} (hv : v ∉ small) (hw : w ∉ small')
    (hvw : IsImageVertex P e v w) {g : O} (hg : g ∈ P) (hgw : e g • w = w) : g • v = v := by
  obtain ⟨u, -, hu⟩ := h'.exists_imageVertex h e.symm (fun x => by simp [he]) hw
  obtain rfl := h.eq_of_imageVertex e he hv hvw hu
  simpa using hu (e g) ((he g).1 hg) hgw

omit h h' in
/-- Independent pairs of stabilisers go to such pairs. -/
theorem noncyclicPair_image {v v₁ : V} {w w₁ : V'} (hvw : IsImageVertex P e v w)
    (hvw₁ : IsImageVertex P e v₁ w₁) (hn : NoncyclicPair P v v₁) :
    NoncyclicPair P' w w₁ := by
  obtain ⟨x, hx, y, hy, hxv, hxv₁, hyv, hyv₁, hind⟩ := hn
  refine ⟨e x, (he x).1 hx, e y, (he y).1 hy, hvw x hx hxv, hvw₁ x hx hxv₁, hvw y hy hyv,
    hvw₁ y hy hyv₁, fun m n hmn => hind m n (e.injective (by rw [map_zpow, map_zpow, hmn]))⟩

omit h h' he in
/-- The image vertices move equivariantly. -/
theorem imageVertex_smul [hP : P.Normal] {v : V} {w : V'} (hvw : IsImageVertex P e v w) (g : O) :
    IsImageVertex P e (g • v) (e g • w) := fun k hk hkv => by
  have h1 := hvw (g⁻¹ * k * g) (by simpa using hP.conj_mem k hk g⁻¹)
    (by rw [mul_smul, mul_smul, hkv, inv_smul_smul])
  rwa [map_mul, map_mul, map_inv, mul_smul, mul_smul, inv_smul_eq_iff] at h1

/-- **Rigid splittings are unique**: an isomorphism matching the torsion free subgroups is
followed by an equivariant isomorphism of the trees that keeps small vertices. -/
theorem exists_equivariant_equiv [P.Normal] [P'.Normal] :
    ∃ f : V ≃ V', (∀ (g : O) v, f (g • v) = e g • f v) ∧
      (∀ v w, T.Adj v w ↔ T'.Adj (f v) (f w)) ∧ ∀ v, v ∈ small ↔ f v ∈ small' := by
  classical
  have he' : ∀ g, g ∈ P' ↔ e.symm g ∈ P := fun g => by simp [he]
  have hsmul : ∀ (g : O) {v}, g • v ∈ small → v ∈ small := fun g v hs => by
    by_contra hv
    obtain ⟨a, b, hab⟩ := (h.rigid v hv).1
    have hmem : ∀ x : ↥(stabilizer O v ⊓ P), (g * x * g⁻¹) • g • v = g • v := fun x => by
      rw [mul_smul, mul_smul, inv_smul_smul, show (x : O) • v = v from x.2.1]
    have hc := (h.small_squares _ hs (g * a * g⁻¹) (‹P.Normal›.conj_mem _ a.2.2 g)
      (g * b * g⁻¹) (‹P.Normal›.conj_mem _ b.2.2 g) (hmem a) (hmem b)).eq
    refine hab (Subtype.ext ?_)
    refine mul_left_cancel (a := g) (mul_right_cancel (b := g⁻¹) ?_)
    simpa [mul_assoc] using hc
  -- the map of rigid vertices
  choose F hF using fun v (hv : v ∉ small) => h.exists_imageVertex h' e he hv
  have hFe : ∀ (g : O) v (hv : v ∉ small) (hgv : g • v ∉ small),
      F (g • v) hgv = e g • F v hv := fun g v hv hgv =>
    h.imageVertex_unique h' e he hgv (hF _ hgv).2 (imageVertex_smul e (hF v hv).2 g)
  have hFinj : ∀ v hv w hw, F v hv = F w hw → v = w := fun v hv w hw hvw => by
    obtain ⟨u, -, hu⟩ := h'.exists_imageVertex h e.symm he' (hF v hv).1
    exact (h.eq_of_imageVertex e he hv (hF v hv).2 hu).symm.trans
      (h.eq_of_imageVertex e he hw (hF w hw).2 (hvw ▸ hu))
  have hFsurj : ∀ w ∉ small', ∃ v hv, F v hv = w := fun w hw => by
    obtain ⟨v, hv, hvw⟩ := h'.exists_imageVertex h e.symm he' hw
    refine ⟨v, hv, h'.eq_of_imageVertex e.symm he' hw hvw ?_⟩
    simpa using (hF v hv).2
  have hFn : ∀ v hv w hw, Neighbours T small v w ↔
      Neighbours T' small' (F v hv) (F w hw) := fun v hv w hw => by
    rw [h.neighbours_iff_noncyclic hv hw, h'.neighbours_iff_noncyclic (hF v hv).1 (hF w hw).1]
    refine and_congr (not_congr ⟨fun hvw => ?_, hFinj v hv w hw⟩)
      ⟨noncyclicPair_image e he (hF v hv).2 (hF w hw).2, fun hn => ?_⟩
    · subst hvw; rfl
    · obtain ⟨x, hx, y, hy, h1, h2, h3, h4, hind⟩ := hn
      have hxP : e.symm x ∈ P := (he' x).1 hx
      have hyP : e.symm y ∈ P := (he' y).1 hy
      exact ⟨e.symm x, hxP, e.symm y, hyP,
        h.smul_eq_of_map h' e he hv (hF v hv).1 (hF v hv).2 hxP (by simpa using h1),
        h.smul_eq_of_map h' e he hw (hF w hw).1 (hF w hw).2 hxP (by simpa using h2),
        h.smul_eq_of_map h' e he hv (hF v hv).1 (hF v hv).2 hyP (by simpa using h3),
        h.smul_eq_of_map h' e he hw (hF w hw).1 (hF w hw).2 hyP (by simpa using h4),
        fun m n hmn => hind m n (e.symm.injective (by rw [map_zpow, map_zpow, hmn]))⟩
  have hFadj : ∀ v hv w hw, T.Adj v w ↔ T'.Adj (F v hv) (F w hw) := fun v hv w hw => by
    by_cases hn : Neighbours T small v w
    · have hn' := (hFn v hv w hw).1 hn
      rw [← not_iff_not, ← h.exists_swap_iff hn, ← h'.exists_swap_iff hn']
      constructor
      · rintro ⟨g, h1, h2⟩
        refine ⟨e g, ?_, ?_⟩
        · rw [← hFe g v hv (h1 ▸ hw)]; congr 1
        · rw [← hFe g w hw (h2 ▸ hv)]; congr 1
      · rintro ⟨g', h1, h2⟩
        have hgv : ∀ u, u ∉ small → e.symm g' • u ∉ small := fun u hu hs =>
          hu (hsmul _ hs)
        have e1 : F (e.symm g' • v) (hgv v hv) = F w hw := by simpa [hFe _ v hv] using h1
        have e2 : F (e.symm g' • w) (hgv w hw) = F v hv := by simpa [hFe _ w hw] using h2
        exact ⟨e.symm g', hFinj _ _ _ _ e1, hFinj _ _ _ _ e2⟩
    · exact ⟨fun ha => absurd ⟨hv, hw, Or.inl ha⟩ hn, fun ha => absurd
        ((hFn v hv w hw).2 ⟨(hF v hv).1, (hF w hw).1, Or.inl ha⟩) hn⟩
  -- the map of small vertices
  have hsmall : ∀ s, s ∈ small → ∃ s' ∈ small', ∀ x (hx : x ∉ small), T.Adj s x →
      T'.Adj s' (F x hx) := fun s hs => by
    obtain ⟨a, b, ha, hb, hab, hiff, -⟩ := h.small_nbrs s hs
    have hn : Neighbours T small a b :=
      ⟨ha, hb, Or.inr ⟨hab, s, hs, (hiff a).2 (Or.inl rfl), (hiff b).2 (Or.inr rfl)⟩⟩
    have hnadj : ¬ T.Adj a b := fun hadj => by
      have h3 := h.isTree.existsUnique_path a b
      have h4 := h3.unique (y₁ := Walk.cons hadj Walk.nil)
        (y₂ := Walk.cons ((hiff a).2 (Or.inl rfl)).symm (Walk.cons ((hiff b).2 (Or.inr rfl))
          Walk.nil)) (by simp [hab]) (by
          simp [hab, ((hiff a).2 (Or.inl rfl)).ne', ((hiff b).2 (Or.inr rfl)).ne])
      simpa using congrArg Walk.length h4
    obtain ⟨-, -, hadj | ⟨-, s', hs', h1, h2⟩⟩ := (hFn a ha b hb).1 hn
    · exact absurd ((hFadj a ha b hb).2 hadj) hnadj
    · refine ⟨s', hs', fun x hx hsx => ?_⟩
      rcases (hiff x).1 hsx with rfl | rfl <;> assumption
  choose Sm hSm using hsmall
  let f : V → V' := fun v => if hv : v ∈ small then Sm v hv else F v hv
  have fsmall : ∀ v (hv : v ∈ small), f v = Sm v hv := fun v hv => dif_pos hv
  have frigid : ∀ v (hv : v ∉ small), f v = F v hv := fun v hv => dif_neg hv
  have fkind : ∀ v, v ∈ small ↔ f v ∈ small' := fun v => by
    by_cases hv : v ∈ small
    · simp [fsmall v hv, hv, (hSm v hv).1]
    · simp [frigid v hv, hv, (hF v hv).1]
  have fadj : ∀ v w, T.Adj v w → T'.Adj (f v) (f w) := fun v w hvw => by
    by_cases hv : v ∈ small
    · have hw := h.notMem_of_adj hv hvw
      rw [fsmall v hv, frigid w hw]
      exact (hSm v hv).2 w hw hvw
    · by_cases hw : w ∈ small
      · rw [fsmall w hw, frigid v hv]
        exact ((hSm w hw).2 v hv hvw.symm).symm
      · rw [frigid v hv, frigid w hw]
        exact (hFadj v hv w hw).1 hvw
  -- a small vertex is the one beside the images of its neighbours
  have funiq : ∀ (s : V) (hs : s ∈ small) (a b : V) (ha : a ∉ small) (hb : b ∉ small), a ≠ b →
      T.Adj s a → T.Adj s b → ∀ s', T'.Adj s' (F a ha) → T'.Adj s' (F b hb) → s' = f s :=
    fun s hs a b ha hb hab hsa hsb s' h1 h2 => h'.small_eq (fun e => hab (hFinj a ha b hb e)) h1 h2
      (fsmall s hs ▸ (hSm s hs).2 a ha hsa) (fsmall s hs ▸ (hSm s hs).2 b hb hsb)
  have finj : Function.Injective f := fun v w hvw => by
    by_cases hv : v ∈ small
    · have hw : w ∈ small := (fkind w).2 (hvw ▸ (fkind v).1 hv)
      obtain ⟨a, b, ha, hb, hab, hiff, -⟩ := h.small_nbrs v hv
      obtain ⟨c, d, hc, hd, hcd, hiff', -⟩ := h.small_nbrs w hw
      have hca : T.Adj v a ∧ T.Adj v b := ⟨(hiff a).2 (Or.inl rfl), (hiff b).2 (Or.inr rfl)⟩
      -- the images of the neighbours of `w` are those of `v`
      obtain ⟨p, q, -, -, hpq, hiff'', -⟩ := h'.small_nbrs _ ((fkind v).1 hv)
      have hmem : ∀ x (hx : x ∉ small), T.Adj v x ∨ T.Adj w x → F x hx = p ∨ F x hx = q :=
        fun x hx hxa => (hiff'' _).1 <| by
          rw [← frigid x hx]
          rcases hxa with hxa | hxa
          exacts [fadj v x hxa, hvw ▸ fadj w x hxa]
      have hsame : ∀ x (hx : x ∉ small), T.Adj w x → x = a ∨ x = b := fun x hx hwx => by
        have h1 := hmem x hx (Or.inr hwx)
        have h2 := hmem a ha (Or.inl hca.1)
        have h3 := hmem b hb (Or.inl hca.2)
        have := hFinj a ha b hb
        have := hFinj x hx a ha
        have := hFinj x hx b hb
        grind
      refine h.small_eq hab hca.1 hca.2 ?_ ?_ <;>
        · have := hsame c hc ((hiff' c).2 (Or.inl rfl))
          have := hsame d hd ((hiff' d).2 (Or.inr rfl))
          have := (hiff' c).2 (Or.inl rfl)
          have := (hiff' d).2 (Or.inr rfl)
          grind
    · have hw : w ∉ small := fun hw => hv ((fkind v).2 (hvw ▸ (fkind w).1 hw))
      exact hFinj v hv w hw (by rw [← frigid v hv, ← frigid w hw, hvw])
  have fsurj : Function.Surjective f := fun w => by
    by_cases hw : w ∈ small'
    · obtain ⟨p, q, hp, hq, hpq, hiff, -⟩ := h'.small_nbrs w hw
      obtain ⟨a, ha, rfl⟩ := hFsurj p hp
      obtain ⟨b, hb, rfl⟩ := hFsurj q hq
      have hw1 := (hiff _).2 (Or.inl rfl)
      have hw2 := (hiff _).2 (Or.inr rfl)
      have hn : Neighbours T' small' (F a ha) (F b hb) :=
        ⟨hp, hq, Or.inr ⟨hpq, w, hw, hw1, hw2⟩⟩
      obtain ⟨-, -, hadj | ⟨hab, s, hs, h1, h2⟩⟩ := (hFn a ha b hb).2 hn
      · have h3 := h'.isTree.existsUnique_path (F a ha) (F b hb)
        have h4 := h3.unique (y₁ := Walk.cons ((hFadj a ha b hb).1 hadj) Walk.nil)
          (y₂ := Walk.cons hw1.symm (Walk.cons hw2 Walk.nil)) (by simp [hpq])
          (by simp [hpq, hw1.ne', hw2.ne])
        simpa using congrArg Walk.length h4
      · exact ⟨s, (funiq s hs a b ha hb hab h1 h2 w hw1 hw2).symm⟩
    · obtain ⟨v, hv, rfl⟩ := hFsurj w hw
      exact ⟨v, frigid v hv⟩
  have fback : ∀ v w, T'.Adj (f v) (f w) → T.Adj v w := fun v w hvw => by
    have key : ∀ s x, s ∈ small → T'.Adj (f s) (f x) → T.Adj s x := fun s x hs hsx => by
      obtain ⟨a, b, ha, hb, hab, hiff, -⟩ := h.small_nbrs s hs
      obtain ⟨p, q, -, -, -, hiff', -⟩ := h'.small_nbrs _ ((fkind s).1 hs)
      have h1 := (hiff' _).1 (fadj s a ((hiff a).2 (Or.inl rfl)))
      have h2 := (hiff' _).1 (fadj s b ((hiff b).2 (Or.inr rfl)))
      have h3 := (hiff' _).1 hsx
      have := finj.ne hab
      refine (hiff x).2 ?_
      have := @finj x a
      have := @finj x b
      grind
    by_cases hv : v ∈ small
    · exact key v w hv hvw
    · by_cases hw : w ∈ small
      · exact (key w v hw hvw.symm).symm
      · rw [frigid v hv, frigid w hw] at hvw
        exact (hFadj v hv w hw).2 hvw
  refine ⟨Equiv.ofBijective f ⟨finj, fsurj⟩, fun g v => ?_, fun v w => ⟨fadj v w, fback v w⟩, fkind⟩
  show f (g • v) = e g • f v
  by_cases hv : v ∈ small
  · obtain ⟨a, b, ha, hb, hab, hiff, -⟩ := h.small_nbrs v hv
    have hga : g • a ∉ small := fun hs => ha (hsmul _ hs)
    have hgb : g • b ∉ small := fun hs => hb (hsmul _ hs)
    have hgv : g • v ∈ small := by
      by_contra hns
      exact hns (by
        have := hsmul g⁻¹ (v := g • v) (by rwa [inv_smul_smul])
        exact this)
    refine (funiq (g • v) hgv (g • a) (g • b) hga hgb
      (fun e => hab (MulAction.injective g e)) (h.preservesAdj g ((hiff a).2 (Or.inl rfl)))
      (h.preservesAdj g ((hiff b).2 (Or.inr rfl))) _ ?_ ?_).symm <;>
        rw [hFe g _ (by assumption)] <;>
      refine h'.preservesAdj _ ?_ <;> rw [← frigid]
    exacts [fadj v a ((hiff a).2 (Or.inl rfl)), fadj v b ((hiff b).2 (Or.inr rfl))]
  · have hgv : g • v ∉ small := fun hs => hv (hsmul _ hs)
    rw [frigid v hv, frigid _ hgv, hFe g v hv hgv]

end IsRigidSplitting

end LowDimensionalTopology.Splitting
