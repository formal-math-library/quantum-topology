/-
The second Betti number of exteriors of tubes in a closed three-manifold grows with the tubes.
-/
import Canon.Lemmas.Manifold.HalfSpaceEmbedding
import Canon.Lemmas.SingularHomology.CircleProductSphere
import Canon.Lemmas.SingularHomology.NoncompactVanishing
import Canon.Lemmas.SingularHomology.TubeExteriorHomotopy
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Betti numbers of exteriors of tubes

Let `X` be a closed three-manifold and `t i : Circle × ℂ → X` finitely many disjoint tubes.  For a
set `S` of tubes let `b₂` be the dimension over a field of the second homology of the exterior of
the unit tubes of `S` and `c` the number of the components of `X` free of the tubes of `S`.  Then
`b₂ - c` does not decrease when tubes are added to `S`.

For one tube this is the Mayer–Vietoris sequence of the complement of the cores: removing the
core costs at most the class of its torus, and this class is lost only when the tube lies in a
component which was closed before.

## Main results

* `finrank_homology_two_coresCompl_insert`: one tube.
* `finrank_homology_two_sub_closedComponents_exterior_mono`: the monotonicity.
-/

noncomputable section

open CategoryTheory AlgebraicTopology Module Set Topology

namespace SingularHomology.TubeRemoval

variable (k : Type) [Field k]

/-- The homology of a contractible space over a field. -/
theorem finite_homology_contractible_and_finrank_eq (Y : Type) [TopologicalSpace Y]
    [ContractibleSpace Y] (n : ℕ) :
    Module.Finite k (((singularHomologyFunctor (ModuleCat.{0} k) n).obj (ModuleCat.of k k)).obj
        (TopCat.of Y)) ∧
      finrank k (((singularHomologyFunctor (ModuleCat.{0} k) n).obj (ModuleCat.of k k)).obj
        (TopCat.of Y)) = if n = 0 then 1 else 0 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simpa using finite_homology_zero_and_finrank_eq_one k Y
  · have := subsingleton_singularHomology_of_contractibleSpace (ModuleCat.of k k) hn (X := Y)
    exact ⟨inferInstance, by rw [if_neg hn, finrank_zero_of_subsingleton]⟩

/-- The product of a circle and a contractible space has the homology of a circle. -/
theorem finite_homology_circle_prod_and_finrank_eq (Y : Type) [TopologicalSpace Y]
    [ContractibleSpace Y] (n : ℕ) :
    Module.Finite k (((singularHomologyFunctor (ModuleCat.{0} k) n).obj (ModuleCat.of k k)).obj
        (TopCat.of (Circle × Y))) ∧
      finrank k (((singularHomologyFunctor (ModuleCat.{0} k) n).obj (ModuleCat.of k k)).obj
        (TopCat.of (Circle × Y))) = if n ≤ 1 then 1 else 0 := by
  have := fun i => (finite_homology_contractible_and_finrank_eq k Y i).1
  rcases n with _ | n
  · simpa using finite_homology_zero_and_finrank_eq_one k (Circle × Y)
  · refine ⟨(finrank_homology_circle_prod k Y n).1, ?_⟩
    rw [(finrank_homology_circle_prod k Y n).2,
      (finite_homology_contractible_and_finrank_eq k Y _).2,
      (finite_homology_contractible_and_finrank_eq k Y _).2]
    rcases n with _ | n <;> simp

/-- The product of two circles and a contractible space has the homology of a torus. -/
theorem finrank_homology_circle_prod_circle_prod (Y : Type) [TopologicalSpace Y]
    [ContractibleSpace Y] :
    (∀ n, Module.Finite k (((singularHomologyFunctor (ModuleCat.{0} k) n).obj
        (ModuleCat.of k k)).obj (TopCat.of (Circle × (Circle × Y))))) ∧
      finrank k (((singularHomologyFunctor (ModuleCat.{0} k) 1).obj (ModuleCat.of k k)).obj
        (TopCat.of (Circle × (Circle × Y)))) = 2 ∧
      finrank k (((singularHomologyFunctor (ModuleCat.{0} k) 2).obj (ModuleCat.of k k)).obj
        (TopCat.of (Circle × (Circle × Y)))) = 1 := by
  have := fun i => (finite_homology_circle_prod_and_finrank_eq k Y i).1
  refine ⟨fun n => ?_, ?_, ?_⟩
  · cases n with
    | zero => exact (finite_homology_zero_and_finrank_eq_one k _).1
    | succ n => exact (finrank_homology_circle_prod k _ n).1
  · rw [(finrank_homology_circle_prod k _ 0).2,
      (finite_homology_circle_prod_and_finrank_eq k Y _).2,
      (finite_homology_circle_prod_and_finrank_eq k Y _).2]
    rfl
  · rw [(finrank_homology_circle_prod k _ 1).2,
      (finite_homology_circle_prod_and_finrank_eq k Y _).2,
      (finite_homology_circle_prod_and_finrank_eq k Y _).2]
    rfl

variable {X : Type} [TopologicalSpace X] {κ : Type} (t : κ → Circle × ℂ → X)
  (ht : ∀ i, IsOpenEmbedding (t i))
  (hd : Pairwise fun i j => Disjoint (range (t i)) (range (t j)))

include ht in
/-- The homology of a tube: a line in degree one, nothing in degree two. -/
theorem homology_range (j : κ) :
    Module.Finite k (subspaceHomology (ModuleCat.of k k) (range (t j)) 1) ∧
      finrank k (subspaceHomology (ModuleCat.of k k) (range (t j)) 1) = 1 ∧
      Subsingleton (subspaceHomology (ModuleCat.of k k) (range (t j)) 2) := by
  have e := fun n => singularHomologyLinearEquivOfHomeomorph (ModuleCat.of k k) n
    (ht j).isEmbedding.toHomeomorph
  have h₁ := finite_homology_circle_prod_and_finrank_eq k ℂ 1
  have h₂ := finite_homology_circle_prod_and_finrank_eq k ℂ 2
  have := h₁.1
  have := h₂.1
  refine ⟨Module.Finite.equiv (e 1), (e 1).finrank_eq.symm.trans h₁.2, ?_⟩
  have : Module.Finite k (subspaceHomology (ModuleCat.of k k) (range (t j)) 2) :=
    Module.Finite.equiv (e 2)
  exact finrank_zero_iff.1 ((e 2).finrank_eq.symm.trans h₂.2)

include ht in
/-- The homology of a punctured tube: that of a torus. -/
theorem homology_punctured (j : κ) :
    (∀ n, Module.Finite k (subspaceHomology (ModuleCat.of k k) (t j '' {p | p.2 ≠ 0}) n)) ∧
      finrank k (subspaceHomology (ModuleCat.of k k) (t j '' {p | p.2 ≠ 0}) 1) = 2 ∧
      finrank k (subspaceHomology (ModuleCat.of k k) (t j '' {p | p.2 ≠ 0}) 2) = 1 := by
  have : ContractibleSpace (Ioi (0 : ℝ)) :=
    (convex_Ioi (0 : ℝ)).contractibleSpace ⟨1, mem_Ioi.2 one_pos⟩
  have hs : {p : Circle × ℂ | p.2 ≠ 0} = univ ×ˢ ({0}ᶜ : Set ℂ) := by
    ext
    simp
  let c : ({0}ᶜ : Set ℂ) ≃ₜ Circle × Ioi (0 : ℝ) := homeomorphUnitSphereProd ℂ
  let h : ↥(t j '' {p | p.2 ≠ 0}) ≃ₜ Circle × (Circle × Ioi (0 : ℝ)) :=
    ((ht j).isEmbedding.homeomorphImage _).symm.trans ((Homeomorph.setCongr hs).trans
      ((Homeomorph.Set.prod _ _).trans ((Homeomorph.Set.univ Circle).prodCongr c)))
  have e := fun n => singularHomologyLinearEquivOfHomeomorph (ModuleCat.of k k) n h
  obtain ⟨hfin, h₁, h₂⟩ := finrank_homology_circle_prod_circle_prod k (Ioi (0 : ℝ))
  exact ⟨fun n => @Module.Finite.equiv _ _ _ _ _ _ _ _ (hfin n) (e n).symm,
    (e 1).finrank_eq.trans h₁, (e 2).finrank_eq.trans h₂⟩

include ht in
/-- The punctured tube carries the homology of the tube. -/
theorem surjective_incl_punctured (j : κ) (n : ℕ) :
    Function.Surjective (subspaceHomologyIncl (ModuleCat.of k k)
      (image_subset_range (t j) {p | p.2 ≠ 0}) n) := by
  let e := (ht j).isEmbedding.toHomeomorph
  let s : C(range (t j), ↥(t j '' {p | p.2 ≠ 0})) :=
    ⟨fun x => ⟨t j ((e.symm x).1, 1), (_ : Circle × ℂ), one_ne_zero, rfl⟩,
      ((ht j).continuous.comp ((continuous_fst.comp e.symm.continuous).prodMk
        continuous_const)).subtype_mk _⟩
  let i : C(↥(t j '' {p | p.2 ≠ 0}), range (t j)) :=
    ⟨inclusion (image_subset_range _ _), continuous_inclusion _⟩
  have hhom : (i.comp s).Homotopic (ContinuousMap.id _) := ⟨
    { toFun := fun q => e ((e.symm q.2).1,
        ((1 - (q.1 : ℝ)) : ℂ) * 1 + ((q.1 : ℝ) : ℂ) * (e.symm q.2).2)
      continuous_toFun := by fun_prop
      map_zero_left := fun x => Subtype.ext (by simp [i, s, e])
      map_one_left := fun x => by
        show e ((e.symm x).1, (1 - ((1 : ℝ) : ℂ)) * 1 + ((1 : ℝ) : ℂ) * (e.symm x).2) = x
        simp }⟩
  intro y
  refine ⟨(((singularHomologyFunctor (ModuleCat.{0} k) n).obj (ModuleCat.of k k)).map
    (TopCat.ofHom s)).hom y, ?_⟩
  have h := singularHomologyFunctor_map_eq_of_homotopic (ModuleCat.of k k) n
    (f := TopCat.ofHom s ≫ TopCat.ofHom i) (g := 𝟙 (TopCat.of (range (t j)))) hhom
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id] at h
  exact congrArg (fun φ => ModuleCat.Hom.hom φ y) h

/-- The components free of the tubes of `S`. -/
def freeComponents (S : Set κ) : Set (ConnectedComponents X) :=
  {C | ∀ i ∈ S, ∀ z, ConnectedComponents.mk (t i z) ≠ C}

include ht in
theorem mk_apply_eq (j : κ) (z w : Circle × ℂ) :
    ConnectedComponents.mk (t j z) = ConnectedComponents.mk (t j w) :=
  ConnectedComponents.coe_eq_coe'.2
    ((isPreconnected_range (ht j).continuous).subset_connectedComponent ⟨w, rfl⟩ ⟨z, rfl⟩)

include ht in
theorem freeComponents_insert (S : Set κ) (j : κ) :
    freeComponents t (insert j S) =
      freeComponents t S \ {ConnectedComponents.mk (t j (1, 0))} := by
  ext C
  simp only [freeComponents, mem_ofPred_eq, mem_sdiff, mem_singleton_iff, forall_mem_insert]
  exact ⟨fun h => ⟨h.2, fun hC => h.1 (1, 0) hC.symm⟩,
    fun h => ⟨fun z hz => h.2 (hz ▸ mk_apply_eq t ht j z _), h.1⟩⟩

variable [T2Space X] [CompactSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]

omit [T2Space X] [CompactSpace X] in
/-- The open subsets of a three-manifold have charts in the half space. -/
theorem exists_isOpenEmbedding_halfSpace {O : Set X} (hO : IsOpen O) (y : O) :
    ∃ (U : Set O) (φ : U → EuclideanHalfSpace 3), IsOpen U ∧ y ∈ U ∧ IsOpenEmbedding φ := by
  let Φ := ((chartAt (EuclideanSpace ℝ (Fin 3)) (y : X)).trans
    (EuclideanHalfSpace.expChart 3)).subtypeRestr (s := ⟨O, hO⟩) ⟨y⟩
  refine ⟨Φ.source, Φ.source.domRestrict Φ, Φ.open_source, ?_, Φ.isOpenEmbedding_restrict⟩
  simp [Φ, EuclideanHalfSpace.expChart]

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X] [CompactSpace X] in
include ht hd in
theorem isCoverSquare_insert [Finite κ] {S : Set κ} {j : κ} (hj : j ∉ S) :
    IsCoverSquare (t j '' {p | p.2 ≠ 0}) (coresCompl t (insert j S)) (range (t j))
      (coresCompl t S) := by
  have hclosed : ∀ T : Set κ, IsOpen (coresCompl t T) := fun T => by
    refine (T.toFinite.isClosed_biUnion fun i _ => (IsCompact.image ?_ (ht i).continuous).isClosed
      ).isOpen_compl
    have : {p : Circle × ℂ | p.2 = 0} = univ ×ˢ {0} := by
      ext
      simp
    rw [this]
    exact isCompact_univ.prod isCompact_singleton
  have hsub : range (t j) ⊆ coresCompl t S := by
    rintro _ ⟨p, rfl⟩ h
    obtain ⟨i, hi, q, -, hq⟩ := mem_iUnion₂.1 h
    exact hj (hd.eq (not_disjoint_iff.2 ⟨t j p, ⟨q, hq⟩, p, rfl⟩) ▸ hi)
  refine ⟨hclosed _, (ht j).isOpen_range, ?_, ?_⟩
  · ext x
    constructor
    · rintro ⟨hx, p, rfl⟩
      exact ⟨p, (apply_mem_coresCompl_iff t _ ht hd (mem_insert j S)).1 hx, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨(apply_mem_coresCompl_iff t _ ht hd (mem_insert j S)).2 hp, p, rfl⟩
  · refine subset_antisymm (union_subset (compl_subset_compl.2
      (biUnion_subset_biUnion_left (subset_insert j S))) hsub) fun x hx => ?_
    by_cases h : x ∈ range (t j)
    · exact Or.inr h
    · refine Or.inl fun hx' => ?_
      obtain ⟨i, hi, q, hq, rfl⟩ := mem_iUnion₂.1 hx'
      rcases hi with rfl | hi
      · exact h ⟨q, rfl⟩
      · exact hx (mem_iUnion₂.2 ⟨i, hi, q, hq, rfl⟩)

omit [CompactSpace X] in
include ht hd in
/-- A top class of the complement of the cores comes from the complement of one core more when
the component of this core meets a tube already removed. -/
theorem surjective_incl_left_three [Finite κ] {S : Set κ} {j : κ} (hj : j ∉ S)
    (hC : ConnectedComponents.mk (t j (1, 0)) ∉ freeComponents t S) :
    Function.Surjective (subspaceHomologyIncl (ModuleCat.of k k)
      (isCoverSquare_insert t ht hd hj).left_subset 3) := by
  have : LocallyConnectedSpace X :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 3)) X
  have sq := isCoverSquare_insert t ht hd hj
  set W := coresCompl t S
  have hW : IsOpen W := sq.union_eq ▸ sq.isOpen_left.union sq.isOpen_right
  set p := t j (1, 0)
  have hp : p ∈ W := sq.right_subset ⟨_, rfl⟩
  set W₀ := connectedComponentIn W p
  have hW₀ : IsOpen W₀ := hW.connectedComponentIn
  have hW₀W : W₀ ⊆ W := connectedComponentIn_subset _ _
  have hW₁ : IsOpen (W \ W₀) := isOpen_iff_mem_nhds.2 fun x hx => by
    refine Filter.mem_of_superset
      (hW.connectedComponentIn.mem_nhds (mem_connectedComponentIn hx.1)) fun y hy =>
        ⟨connectedComponentIn_subset _ _ hy, fun hy₀ => hx.2 ?_⟩
    rw [show W₀ = connectedComponentIn W x from
      (connectedComponentIn_eq hy₀).trans (connectedComponentIn_eq hy).symm]
    exact mem_connectedComponentIn hx.1
  have htube : range (t j) ⊆ W₀ :=
    (isPreconnected_range (ht j).continuous).subset_connectedComponentIn ⟨_, rfl⟩ sq.right_subset
  have hrest : W \ W₀ ⊆ coresCompl t (insert j S) := fun x hx => by
    rcases (show x ∈ coresCompl t (insert j S) ∪ range (t j) from sq.union_eq.symm ▸ hx.1)
      with h | h
    exacts [h, absurd (htube h) hx.2]
  have hsq : IsCoverSquare (∅ : Set X) W₀ (W \ W₀) W :=
    ⟨hW₀, hW₁, inter_sdiff_self _ _, union_sdiff_cancel hW₀W⟩
  have : PreconnectedSpace W₀ := Subtype.preconnectedSpace isPreconnected_connectedComponentIn
  have : NoncompactSpace W₀ := not_compactSpace_iff.1 fun hc => hC fun i hi z hz => by
    have hclosed : IsClopen W₀ := ⟨(isCompact_iff_compactSpace.2 hc).isClosed, hW₀⟩
    have hmem : t i (z.1, 0) ∈ connectedComponent p :=
      ConnectedComponents.coe_eq_coe'.1 ((mk_apply_eq t ht i _ z).trans hz)
    exact hW₀W (hclosed.connectedComponent_subset (mem_connectedComponentIn hp) hmem)
      (mem_iUnion₂.2 ⟨i, hi, _, rfl, rfl⟩)
  have : Subsingleton (subspaceHomology (ModuleCat.of k k) W₀ 3) :=
    subsingleton_singularHomology_of_noncompactSpace k
      (exists_isOpenEmbedding_halfSpace hW₀) (ModuleCat.of k k) (LinearEquiv.refl k k)
  have : IsEmpty ((∅ : Set X) : Type) := isEmpty_coe_sort.2 rfl
  have : Subsingleton (subspaceHomology (ModuleCat.of k k) (∅ : Set X) 2) :=
    subsingleton_singularHomology_of_totallyDisconnectedSpace _ two_ne_zero _
  intro x
  obtain ⟨u, v, rfl⟩ := (hsq.bd_eq_zero_iff (ModuleCat.of k k) 2 x).1 (Subsingleton.elim _ _)
  refine ⟨-subspaceHomologyIncl (ModuleCat.of k k) hrest 3 v, ?_⟩
  rw [Subsingleton.elim u 0, map_zero, zero_sub, map_neg, subspaceHomologyIncl_incl]

include ht hd in
/-- **Removing the core of one more tube.** -/
theorem finrank_homology_two_coresCompl_insert [Finite κ] {S : Set κ} {j : κ} (hj : j ∉ S) :
    (finrank k (subspaceHomology (ModuleCat.of k k) (coresCompl t S) 2) : ℤ) -
        (freeComponents t S).ncard ≤
      (finrank k (subspaceHomology (ModuleCat.of k k) (coresCompl t (insert j S)) 2) : ℤ) -
        (freeComponents t (insert j S)).ncard := by
  have : LocallyConnectedSpace X :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 3)) X
  have hfc : (freeComponents t S).Finite := Set.toFinite _
  have sq := isCoverSquare_insert t ht hd hj
  obtain ⟨_, hV₁, _⟩ := homology_range k t ht j
  obtain ⟨hQfin, hQ₁, hQ₂⟩ := homology_punctured k t ht j
  let f := subspaceHomologyIncl (ModuleCat.of k k) sq.left_subset 2
  let i₂ := subspaceHomologyIncl (ModuleCat.of k k) sq.subset_left 2
  let g := subspaceHomologyIncl (ModuleCat.of k k) sq.subset_right 1
  let δ := sq.bd (ModuleCat.of k k) 1
  have hkerf : LinearMap.ker f = LinearMap.range i₂ := by
    ext u
    refine ⟨fun hu => ?_, ?_⟩
    · obtain ⟨z, hz, -⟩ := (sq.incl_eq_incl_iff (ModuleCat.of k k) 2 u 0).1
        ((LinearMap.mem_ker.1 hu).trans (map_zero _).symm)
      exact ⟨z, hz⟩
    · rintro ⟨z, rfl⟩
      refine LinearMap.mem_ker.2 (((sq.incl_eq_incl_iff (ModuleCat.of k k) 2 _ 0).2
        ⟨z, rfl, Subsingleton.elim _ _⟩).trans (map_zero _))
  have hkerδ : LinearMap.ker δ = LinearMap.range f := by
    ext x
    refine ⟨fun hx => ?_, ?_⟩
    · obtain ⟨u, v, rfl⟩ := (sq.bd_eq_zero_iff (ModuleCat.of k k) 1 x).1 hx
      exact ⟨u, by rw [Subsingleton.elim v 0, map_zero, sub_zero]⟩
    · rintro ⟨u, rfl⟩
      exact (sq.bd_eq_zero_iff (ModuleCat.of k k) 1 _).2 ⟨u, 0, by simp [f]⟩
  have hδ : LinearMap.range δ ≤ LinearMap.ker g := by
    rintro _ ⟨x, rfl⟩
    exact sq.incl_right_bd (ModuleCat.of k k) 1 x
  have := hQfin 1
  have := hQfin 2
  have hg : finrank k (LinearMap.ker g) = 1 := by
    have h := LinearMap.finrank_range_add_finrank_ker g
    rw [LinearMap.range_eq_top.2 (surjective_incl_punctured k t ht j 1), finrank_top] at h
    omega
  have hδ₁ : finrank k (LinearMap.range δ) ≤ 1 := (Submodule.finrank_mono hδ).trans hg.le
  have hcard := freeComponents_insert t ht S j
  by_cases hfin : Module.Finite k (subspaceHomology (ModuleCat.of k k) (coresCompl t S) 2)
  · have : Module.Finite k (subspaceHomology (ModuleCat.of k k) (coresCompl t (insert j S)) 2) := by
      have : Module.Finite k (LinearMap.ker f) := hkerf ▸ inferInstance
      have : Module.Finite k (_ ⧸ LinearMap.ker f) :=
        Module.Finite.equiv f.quotKerEquivRange.symm
      exact Module.Finite.of_submodule_quotient (LinearMap.ker f)
    have hW : finrank k (LinearMap.range δ) + finrank k (LinearMap.ker δ) =
        finrank k (subspaceHomology (ModuleCat.of k k) (coresCompl t S) 2) :=
      LinearMap.finrank_range_add_finrank_ker δ
    have hU : finrank k (LinearMap.range f) + finrank k (LinearMap.ker f) =
        finrank k (subspaceHomology (ModuleCat.of k k) (coresCompl t (insert j S)) 2) :=
      LinearMap.finrank_range_add_finrank_ker f
    rw [hkerδ] at hW
    change finrank k (LinearMap.range δ) + finrank k (LinearMap.range f) = _ at hW
    rw [hkerf] at hU
    by_cases hC : ConnectedComponents.mk (t j (1, 0)) ∈ freeComponents t S
    · have := ncard_sdiff_singleton_add_one hC hfc
      rw [hcard]
      omega
    · have hi : Function.Injective i₂ := (injective_iff_map_eq_zero _).2 fun z hz => by
        obtain ⟨x, rfl⟩ := (sq.exists_bd_eq_iff (ModuleCat.of k k) 2 z).2
          ⟨hz, Subsingleton.elim _ _⟩
        obtain ⟨u, rfl⟩ := surjective_incl_left_three k t ht hd hj hC x
        exact (sq.bd_eq_zero_iff (ModuleCat.of k k) 2 _).2 ⟨u, 0, by simp⟩
      have hi₂ := LinearMap.finrank_range_of_inj hi
      rw [hcard, sdiff_singleton_eq_self hC]
      omega
  · have hU : ¬ Module.Finite k
        (subspaceHomology (ModuleCat.of k k) (coresCompl t (insert j S)) 2) := fun h => hfin <| by
      have : Module.Finite k (LinearMap.range f) := inferInstance
      have : Module.Finite k (LinearMap.ker δ) := hkerδ ▸ this
      have : Module.Finite k (LinearMap.range δ) := inferInstance
      have : Module.Finite k (_ ⧸ LinearMap.ker δ) :=
        Module.Finite.equiv δ.quotKerEquivRange.symm
      exact Module.Finite.of_submodule_quotient (LinearMap.ker δ)
    rw [finrank_of_not_finite hfin, finrank_of_not_finite hU, hcard]
    have := ncard_le_ncard (sdiff_subset : freeComponents t S \ {_} ⊆ _) hfc
      (s := freeComponents t S \ {ConnectedComponents.mk (t j (1, 0))})
    omega

include ht hd in
/-- **The second Betti number less the number of closed components grows with the tubes.** -/
theorem finrank_homology_two_sub_closedComponents_exterior_mono [Finite κ] (S : Set κ) :
    (finrank k (((singularHomologyFunctor (ModuleCat.{0} k) 2).obj (ModuleCat.of k k)).obj
        (TopCat.of ↥(⋃ i ∈ S, t i '' {p | ‖p.2‖ < 1})ᶜ)) : ℤ) -
        Nat.card {C : ConnectedComponents X // ∀ i ∈ S, ∀ z, ConnectedComponents.mk (t i z) ≠ C} ≤
      (finrank k (((singularHomologyFunctor (ModuleCat.{0} k) 2).obj (ModuleCat.of k k)).obj
        (TopCat.of ↥(⋃ i, t i '' {p | ‖p.2‖ < 1})ᶜ)) : ℤ) -
        Nat.card {C : ConnectedComponents X // ∀ i, ∀ z, ConnectedComponents.mk (t i z) ≠ C} := by
  have key : ∀ T : Set κ, T.Finite →
      (finrank k (subspaceHomology (ModuleCat.of k k) (coresCompl t S) 2) : ℤ) -
          (freeComponents t S).ncard ≤
        (finrank k (subspaceHomology (ModuleCat.of k k) (coresCompl t (S ∪ T)) 2) : ℤ) -
          (freeComponents t (S ∪ T)).ncard := fun T hT => by
    induction T, hT using Set.Finite.induction_on with
    | empty => rw [union_empty]
    | @insert a T _ _ ih =>
      rw [union_insert]
      by_cases ha : a ∈ S ∪ T
      · rwa [insert_eq_of_mem ha]
      · exact ih.trans (finrank_homology_two_coresCompl_insert k t ht hd ha)
  have hext : ∀ T : Set κ, finrank k (subspaceHomology (ModuleCat.of k k) (coresCompl t T) 2) =
      finrank k (((singularHomologyFunctor (ModuleCat.{0} k) 2).obj (ModuleCat.of k k)).obj
        (TopCat.of ↥(exterior t T))) := fun T => by
    obtain ⟨e, -⟩ := exists_homotopyEquiv t T ht hd T.toFinite
    exact (singularHomologyLinearEquivOfHomotopyEquiv (ModuleCat.of k k) 2 e).finrank_eq.symm
  have h := key univ finite_univ
  rw [union_univ, hext, hext, exterior, exterior, biUnion_univ,
    show freeComponents t (univ : Set κ) = {C | ∀ i, ∀ z, ConnectedComponents.mk (t i z) ≠ C} by
      simp [freeComponents], ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq] at h
  exact h

end SingularHomology.TubeRemoval

end
