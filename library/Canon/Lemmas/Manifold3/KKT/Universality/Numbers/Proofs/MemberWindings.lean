/-
The winding functions of the nodes of a subfamily of Y-graphs on its framed link.
-/
import Canon.Lemmas.Manifold3.KKT.Universality.Framing.MemberTurn
import Canon.Lemmas.Manifold3.KKT.Universality.Numbers.Proofs.MemberGluing

/-!
# The winding functions of a subfamily

The framed link of a subfamily of Y-graphs consists of the components at the slots of the nodes
and of their partners at the leaves.  The winding function of a slot is continuous off the node
components; on these it has degree one on its own meridian, zero on the others and on all
parallels; on the parallels of the leaf components it has non-zero degree exactly on that of the
partner.

## Main results

* `Manifold3.KKT.exists_leaf_partnerPlace`: the partner of a slot is a leaf.
* `Manifold3.KKT.exists_nodeWindingMeridian`: the degrees on the meridians.
* `Manifold3.KKT.exists_memberWindings`: the family.

This file contains lemmas and auxiliary definitions only.
-/

open Set Function Clasper
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace Manifold3.KKT

open Node

/-- In a Y-graph the partner of a slot of the node is a leaf. -/
theorem exists_leaf_partnerPlace {nl nd nn ne : ℕ}
    (ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool) (hn : nn = 1) (hl : nl = 3)
    (hd : nd = 0) (hc : (incidenceGraph ends).Connected) (q : Fin nn × Fin 3) :
    ∃ l, partnerPlace ends (Sum.inr (Sum.inr q)) = Sum.inl l := by
  choose f hf using exists_partnerPlace_leaf ends hd hc ⟨0, by omega⟩
  have hinj : Injective f := fun a b e => Sum.inl_injective (by
    rw [← partnerPlace_partnerPlace ends (Sum.inl a), hf, e, ← hf, partnerPlace_partnerPlace])
  have hbij : Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).2 ⟨hinj, by simp [hn, hl]⟩
  obtain ⟨l, rfl⟩ := hbij.2 q
  exact ⟨l, by rw [← hf l, partnerPlace_partnerPlace]⟩

section

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {γ : Set M}
  {nl nd nn ne : ℕ} {leaf : Fin nl → Set M} {diskLeaf : Fin nd → Set M} {node : Fin nn → Set M}
  {edge : Fin ne → Set M} {ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool}
  {twist : Fin ne → Bool} {χ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M}
  (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
include h

/-- The winding function of a slot on the meridian of a component, and its degree. -/
theorem exists_nodeWindingMeridian (v : Fin nn) (k : Fin 3)
    (x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3) :
    ∃ g : C(Circle, Circle), (∀ z : Circle, (g z : ℂ) = nodeWinding χ v k
        (χ (endConstituent x) (slotRot (endSlot x) (stdTube (0, (z : ℂ)))))) ∧
      Circle.degree g = if x = Sum.inr (Sum.inr (v, k)) then 1 else 0 := by
  let p : Circle → M := fun z => χ (endConstituent x) (slotRot (endSlot x) (stdTube (0, (z : ℂ))))
  have hdom : ∀ z : Circle, slotRot (endSlot x) (stdTube (0, (z : ℂ))) ∈
      chartDomain (endConstituent x) := fun z =>
    slotRot_stdTube_mem_chartDomain_of_norm_le_two x 0 ((Circle.norm_coe z).le.trans one_le_two)
  have hoff : ∀ z : Circle, p z ∉ nodeCore χ v k := fun z =>
    tube_notMem_nodeCore h v k x 0 (Circle.norm_coe z).le fun t => stdTube_circle_ne t z
  have hp : Continuous p := (h.1 _).continuousOn.comp_continuous
    ((contDiff_slotRot _).continuous.comp (contDiff_stdTube.continuous.comp
      (continuous_const.prodMk continuous_subtype_val))) hdom
  let g : C(Circle, Circle) :=
    ⟨fun z => ⟨nodeWinding χ v k (p z), mem_sphere_zero_iff_norm.2 (norm_nodeWinding _ _ _)⟩,
      (continuous_iff_continuousAt.2 fun z =>
        (contMDiffAt_nodeWinding h v k (hoff z)).continuousAt.comp hp.continuousAt).subtype_mk _⟩
  refine ⟨g, fun z => rfl, ?_⟩
  have hval : ∀ s, (g (Circle.exp s) : ℂ) = nodeWinding χ v k (χ (endConstituent x)
      (slotRot (endSlot x) (stdTube (0, Complex.exp ((s : ℂ) * Complex.I))))) := fun s => by
    show nodeWinding χ v k (p (Circle.exp s)) = _
    simp only [p, Circle.coe_exp]
  have hγ : ContMDiff 𝓘(ℝ) (𝓡 3) ∞ (fun s : ℝ => χ (endConstituent x)
      (slotRot (endSlot x) (stdTube (0, Complex.exp ((s : ℂ) * Complex.I))))) := fun s =>
    ((h.1 _).contMDiffAt ((isOpen_chartDomain _).mem_nhds
      (slotRot_stdTube_mem_chartDomain_of_norm_le_two x 0
        ((Complex.norm_exp_ofReal_mul_I s).le.trans one_le_two)))).comp s
      (((contDiff_slotRot _).comp (contDiff_stdTube.comp (contDiff_const.prodMk
        (Complex.contDiff_exp.comp
          (Complex.ofRealCLM.contDiff.mul contDiff_const))))).contMDiff.contMDiffAt)
  have hF : ∀ s : ℝ, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ (nodeWinding χ v k)
      (χ (endConstituent x) (slotRot (endSlot x) (stdTube (0, Complex.exp ((s : ℂ) * Complex.I))))) :=
    fun s => contMDiffAt_nodeWinding h v k (by simpa [p] using hoff (Circle.exp s))
  have e := (loopIntegral_angularForm (norm_nodeWinding v k) hγ hF g hval).symm.trans
    (loopIntegral_meridian h v k x)
  split_ifs at e ⊢ <;> exact_mod_cast e

end

variable {M : BordismB.ClosedOrientedManifold 3} {d : ℕ}
  {S : Fin d → Clasper.GraphClasper M.orientation (∅ : Set M.carrier)}
  {κ : ∀ i, Fin (S i).numEdges × Bool → ℝ × ℂ → M.carrier} {U : Fin d → Set M.carrier}
  {s : Finset (Fin d)} {N : BordismB.ClosedOrientedManifold 3}

/-- **The winding functions of a subfamily**: its components are node components and their
partners, and the winding functions detect the meridians of the former and the parallels of the
latter. -/
theorem exists_memberWindings (hS : ∀ i, (S i).IsYGraph ∧ (S i).IsSurgeryTube (U i) (κ i))
    (hU : Pairwise fun i j => Disjoint (U i) (U j))
    (hsurg : Clasper.IsTubeSurgery M.orientation
      (fun p : (Σ i : s, Fin (S i).numEdges × Bool) => κ p.1 p.2) N.orientation) :
    ∃ (ι : Type) (e : ι ⊕ ι ≃ memberSet S s) (Φ : ι → M.carrier → Circle),
      (∀ q, ContinuousOn (Φ q)
        (⋃ a, Canon.coreCircle
          (tubeCircleForm (fun p : memberSet S s => memberTubes κ p) (e (.inl a))))ᶜ) ∧
      (∀ q a (f : C(Circle, Circle)), (∀ z, f z = Φ q
        (tubeCircleForm (fun p : memberSet S s => memberTubes κ p) (e (.inl a)) (z, 1))) →
        Circle.degree f = 0) ∧
      (∀ q a (f : C(Circle, Circle)), (∀ z : Circle, f z = Φ q
        (tubeCircleForm (fun p : memberSet S s => memberTubes κ p) (e (.inl a)) (1, z))) →
        (Circle.degree f ≠ 0 ↔ a = q)) ∧
      ∀ q a (f : C(Circle, Circle)), (∀ z, f z = Φ q
        (tubeCircleForm (fun p : memberSet S s => memberTubes κ p) (e (.inr a)) (z, 1))) →
        (Circle.degree f ≠ 0 ↔ a = q) := by
  classical
  choose ends twist χ hat hUeq hκ using fun i => (hS i).2
  have hleaf : ∀ i (q : Fin (S i).numNodes × Fin 3),
      ∃ l, partnerPlace (ends i) (Sum.inr (Sum.inr q)) = Sum.inl l := fun i =>
    exists_leaf_partnerPlace (ends i) (hS i).1.1 (hS i).1.2.1 (hS i).1.2.2.1
      ((hat i).connected_incidenceGraph (hS i).1.2.2.2)
  let ι : Type := Σ i : s, Fin (S i).numNodes × Fin 3
  let place : ι ⊕ ι → memberSet S s := Sum.elim
    (fun a => ⟨⟨a.1, ends a.1 (Sum.inr (Sum.inr a.2))⟩, a.1.2⟩)
    (fun a => ⟨⟨a.1, ends a.1 (partnerPlace (ends a.1) (Sum.inr (Sum.inr a.2)))⟩, a.1.2⟩)
  have hbij : Bijective place := by
    constructor
    · rintro (⟨⟨i, hi⟩, q⟩ | ⟨⟨i, hi⟩, q⟩) (⟨⟨j, hj⟩, q'⟩ | ⟨⟨j, hj⟩, q'⟩) e <;>
        replace e := congrArg Subtype.val e <;>
        simp only [place, Sum.elim_inl, Sum.elim_inr] at e <;>
        obtain ⟨rfl, e⟩ := Sigma.mk.inj_iff.1 e <;>
        have e' := (ends i).injective (eq_of_heq e)
      · rw [Sum.inr_injective (Sum.inr_injective e')]
      · obtain ⟨l, hl⟩ := hleaf i q'
        simp [hl] at e'
      · obtain ⟨l, hl⟩ := hleaf i q
        simp [hl] at e'
      · have := congrArg (partnerPlace (ends i)) e'
        rw [partnerPlace_partnerPlace, partnerPlace_partnerPlace] at this
        rw [Sum.inr_injective (Sum.inr_injective this)]
    · rintro ⟨⟨i, c⟩, hi⟩
      obtain ⟨x, rfl⟩ := (ends i).surjective c
      rcases x with l | dl | q
      · obtain ⟨q, hq⟩ := exists_partnerPlace_leaf (ends i) (hS i).1.2.2.1
          ((hat i).connected_incidenceGraph (hS i).1.2.2.2)
          ⟨0, by rw [(hS i).1.1]; exact one_pos⟩ l
        refine ⟨.inr ⟨⟨i, hi⟩, q⟩, ?_⟩
        simp [place, ← hq, partnerPlace_partnerPlace]
      · exact (Fin.cast (hS i).1.2.2.1 dl).elim0
      · exact ⟨.inl ⟨⟨i, hi⟩, q⟩, rfl⟩
  set T := tubeCircleForm fun p : memberSet S s => memberTubes κ p
  let Φ : ι → M.carrier → Circle := fun q x =>
    ⟨nodeWinding (χ q.1) q.2.1 q.2.2 x, mem_sphere_zero_iff_norm.2 (norm_nodeWinding _ _ _)⟩
  -- a point of a solid torus of another member
  have hfar : ∀ (q : ι) (p : memberSet S s) (z : Circle) {w : ℂ}, ‖w‖ ≤ 1 →
      (p.1.1 : Fin d) ≠ q.1 → Φ q (T p (z, w)) = 1 := by
    intro q p z w hw hne
    refine Circle.ext (nodeWinding_eq_one (hat q.1) q.2.1 q.2.2 fun hmem => ?_)
    refine Set.disjoint_left.1 (hU hne)
      (memberTubes_mem (fun i => (hS i).2) p.1 (z : ℂ).arg hw) ?_
    obtain ⟨y, hy, e⟩ := hmem
    rw [hUeq]
    exact mem_iUnion.2 ⟨Sum.inr (Sum.inr q.2.1), slotRot q.2.2 y,
      slotRot_mem_nodeDomain_of_mem_windingBox q.2.2 (domeSupport_subset_windingBox hy), e⟩
  -- the values on the solid tori of the own member
  have hnear : ∀ (i : Fin d) (hi : i ∈ s) (x : Fin (S i).numLeaves ⊕ Fin (S i).numDiskLeaves ⊕
      Fin (S i).numNodes × Fin 3) (z : Circle) {w : ℂ}, ‖w‖ ≤ 1 →
      T ⟨⟨i, ends i x⟩, hi⟩ (z, w) =
        χ i (endConstituent x) (slotRot (endSlot x) (stdTube ((z : ℂ).arg, w))) :=
    fun i hi x z w hw => hκ i x _ w hw
  refine ⟨ι, Equiv.ofBijective place hbij, Φ, fun q => ?_, fun q a f hf => ?_, fun q a f hf => ?_,
    fun q a f hf => ?_⟩
  · intro x hx
    have hxc : x ∉ nodeCore (χ q.1) q.2.1 q.2.2 := by
      rintro ⟨t, rfl⟩
      refine hx (mem_iUnion.2 ⟨q, Circle.exp t, ?_⟩)
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp t))
      show memberTubes κ ⟨q.1, ends q.1 (Sum.inr (Sum.inr q.2))⟩
        (((Circle.exp t : Circle) : ℂ).arg, 0) = _
      rw [hm]
      exact ((periodic_memberTubes hsurg
        (p := ⟨q.1, ends q.1 (Sum.inr (Sum.inr q.2))⟩) q.1.2 0).int_mul m t).trans
          (hκ q.1 (Sum.inr (Sum.inr q.2)) t 0 (by simp))
    have hc : ContinuousAt (Subtype.val ∘ Φ q) x :=
      (contMDiffAt_nodeWinding (hat q.1) q.2.1 q.2.2 hxc).continuousAt
    exact (Topology.IsInducing.subtypeVal.continuousAt_iff.2 hc).continuousWithinAt
  · obtain ⟨i, q⟩ := q
    obtain ⟨j, a⟩ := a
    by_cases hji : j = i
    · subst hji
      obtain ⟨g, hg, hgd⟩ := exists_nodeWindingLoop (hat j) q.1 q.2 (Sum.inr (Sum.inr a))
        one_pos le_rfl
      rw [show f = g from ContinuousMap.ext fun z => Circle.ext (by
        rw [hf, hg, Complex.ofReal_one]
        exact congrArg (nodeWinding (χ j) q.1 q.2) (hnear j j.2 _ z (by simp))), hgd, if_neg]
      rintro he
      obtain ⟨l, hl⟩ := hleaf j q
      simpa [hl] using (ne_and_edge_eq_iff (ends j)).1 he
    · rw [show f = ContinuousMap.const Circle 1 from ContinuousMap.ext fun z =>
        (hf z).trans (hfar ⟨i, q⟩ _ z (by simp) fun e => hji (Subtype.ext e)), Circle.degree_const]
  · obtain ⟨i, q⟩ := q
    obtain ⟨j, a⟩ := a
    by_cases hji : j = i
    · subst hji
      obtain ⟨g, hg, hgd⟩ := exists_nodeWindingMeridian (hat j) q.1 q.2 (Sum.inr (Sum.inr a))
      rw [show f = g from ContinuousMap.ext fun z => Circle.ext (by
        rw [hf, hg]
        refine congrArg (nodeWinding (χ j) q.1 q.2)
          ((hnear j j.2 _ 1 (Circle.norm_coe z).le).trans ?_)
        rw [Circle.coe_one, Complex.arg_one]), hgd]
      simp only [ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not, Prod.mk.eta,
        Sum.inr.injEq]
      exact ⟨fun e => by rw [e], fun e => eq_of_heq (Sigma.mk.inj_iff.1 e).2⟩
    · rw [show f = ContinuousMap.const Circle 1 from ContinuousMap.ext fun z =>
        (hf z).trans (hfar ⟨i, q⟩ _ 1 (Circle.norm_coe z).le fun e => hji (Subtype.ext e)),
        Circle.degree_const]
      exact iff_of_false (by simp) fun e => hji (congrArg Sigma.fst e)
  · obtain ⟨i, q⟩ := q
    obtain ⟨j, a⟩ := a
    by_cases hji : j = i
    · subst hji
      obtain ⟨g, hg, hgd⟩ := exists_nodeWindingLoop (hat j) q.1 q.2
        (partnerPlace (ends j) (Sum.inr (Sum.inr a))) one_pos le_rfl
      rw [show f = g from ContinuousMap.ext fun z => Circle.ext (by
        rw [hf, hg, Complex.ofReal_one]
        exact congrArg (nodeWinding (χ j) q.1 q.2) (hnear j j.2 _ z (by simp))), hgd]
      simp only [ne_and_edge_eq_iff]
      constructor
      · intro hne
        by_cases he : partnerPlace (ends j) (Sum.inr (Sum.inr a)) =
            partnerPlace (ends j) (Sum.inr (Sum.inr (q.1, q.2)))
        · have := congrArg (partnerPlace (ends j)) he
          rw [partnerPlace_partnerPlace, partnerPlace_partnerPlace] at this
          rw [Sum.inr_injective (Sum.inr_injective this)]
        · rw [if_neg he] at hne
          exact absurd rfl hne
      · intro he
        obtain rfl : a = q := eq_of_heq (Sigma.mk.inj_iff.1 he).2
        rw [if_pos rfl]
        split_ifs <;> simp
    · rw [show f = ContinuousMap.const Circle 1 from ContinuousMap.ext fun z =>
        (hf z).trans (hfar ⟨i, q⟩ _ z (by simp) fun e => hji (Subtype.ext e)), Circle.degree_const]
      exact iff_of_false (by simp) fun e => hji (congrArg Sigma.fst e)

end Manifold3.KKT

end
