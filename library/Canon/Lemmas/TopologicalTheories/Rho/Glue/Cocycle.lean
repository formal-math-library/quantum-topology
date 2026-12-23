/-
The coefficient system of the glued manifold.
-/
import Canon.Lemmas.TopologicalTheories.Rho.Glue.Glued
import Canon.Lemmas.TopologicalTheories.Rho.Transport
import Canon.Lemmas.TopologicalFour.LTwoSignature.GroupCocycle

/-!
# Gluing coefficient systems

Two cocycles on the pieces of a glued manifold that induce the same homomorphism on the seam come,
after changes of trivialisation, from one cocycle of the glued manifold: flatten a band of the
collar onto the seam and take the two values on the simplices small for the two thickened pieces.

## Main results

* `FarTopology.Rho.Glued.exists_cocycle`: the cocycle.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology Set Function Topology SingularSimplex
open TopManifold TopManifold.IsEquivariantL2Signature TopologicalFour TopologicalFour.InfiniteRank
open SingularSubdivision (IsSmall)

noncomputable section

namespace FarTopology.Rho

/-- A map into the range of an embedding, lifted through it. -/
def liftThrough {V X Y : Type} [TopologicalSpace V] [TopologicalSpace X] [TopologicalSpace Y]
    {e : C(V, X)} (he : IsEmbedding e) (f : C(Y, X)) (hf : ∀ y, f y ∈ range e) : C(Y, V) :=
  ⟨fun y => he.toHomeomorph.symm ⟨f y, hf y⟩, by fun_prop⟩

/-- The lift maps back to the map. -/
theorem apply_liftThrough {V X Y : Type} [TopologicalSpace V] [TopologicalSpace X]
    [TopologicalSpace Y] {e : C(V, X)} (he : IsEmbedding e) (f : C(Y, X))
    (hf : ∀ y, f y ∈ range e) (y : Y) : e (liftThrough he f hf y) = f y :=
  congrArg Subtype.val (he.toHomeomorph.apply_symm_apply ⟨f y, hf y⟩)

variable {M V W X : Type} [TopologicalSpace M] [TopologicalSpace V] [TopologicalSpace W]
  [TopologicalSpace X] {iV : C(M, V)} {iW : C(M, W)} {Γ : Type} [Group Γ]

namespace Glued

variable [T2Space X] [CompactSpace M] (G : Glued iV iW X)

/-- The retraction of the thickened first piece to the first manifold. -/
def retractA : C(G.seam.nhdA, V) :=
  liftThrough G.isEmbedding_eA
    ((deformationEnd G.seam.flatten).comp ⟨Subtype.val, continuous_subtype_val⟩)
    fun y => G.range_eA.symm ▸ G.seam.flatten_one_nhdA y.2

/-- The retraction of the thickened second piece to the second manifold. -/
def retractB : C(G.seam.nhdB, W) :=
  liftThrough G.isEmbedding_eB
    ((deformationEnd G.seam.flatten).comp ⟨Subtype.val, continuous_subtype_val⟩)
    fun y => G.range_eB.symm ▸ G.seam.flatten_one_nhdB y.2

/-- The retraction followed by the embedding is the flattening. -/
theorem eA_retractA (y : G.seam.nhdA) : G.eA (G.retractA y) = G.seam.flatten (1, y) :=
  apply_liftThrough _ _ _ y

/-- The same on the second piece. -/
theorem eB_retractB (y : G.seam.nhdB) : G.eB (G.retractB y) = G.seam.flatten (1, y) :=
  apply_liftThrough _ _ _ y

/-- A simplex inside a set, as a simplex of that set. -/
def inSet {n : ℕ} {U : Set X} (e : Twisted.Simplex X n) (h : range (toMap e) ⊆ U) :
    C(stdSimplex ℝ (Fin (n + 1)), U) :=
  ⟨fun t => ⟨toMap e t, h (mem_range_self t)⟩, (toMap e).continuous.subtype_mk _⟩

/-- In the band the retractions agree with one map to the seam. -/
theorem exists_seam_lift {n : ℕ} (e : C(stdSimplex ℝ (Fin (n + 1)), X))
    (hA : ∀ t, e t ∈ G.seam.nhdA) (hB : ∀ t, e t ∈ G.seam.nhdB) :
    ∃ e' : C(stdSimplex ℝ (Fin (n + 1)), M),
      (∀ t, iV (e' t) = G.retractA ⟨e t, hA t⟩) ∧ ∀ t, iW (e' t) = G.retractB ⟨e t, hB t⟩ := by
  have hmem : ∀ t, G.seam.flatten (1, e t) ∈ range G.seam.mid := fun t => by
    obtain ⟨⟨s, y⟩, ⟨hs, -⟩, hsy⟩ := G.seam.nhdA_inter_nhdB_subset ⟨hA t, hB t⟩
    exact ⟨y, by rw [← hsy, G.seam.flatten_one_collar hs.1 hs.2]⟩
  refine ⟨liftThrough G.seam.isEmbedding_mid ((deformationEnd G.seam.flatten).comp e) hmem,
    fun t => G.isEmbedding_eA.injective ?_, fun t => G.isEmbedding_eB.injective ?_⟩
  · rw [G.eA_retractA, ← ContinuousMap.comp_apply G.eA iV, G.eA_comp]
    exact apply_liftThrough _ _ _ t
  · rw [G.eB_retractB, ← ContinuousMap.comp_apply G.eB iW, G.eB_comp]
    exact apply_liftThrough _ _ _ t

open Classical in
/-- The glued values on the simplices small for the two thickened pieces. -/
def glueValue (aV : singularCochain V Γ 1) (aW : singularCochain W Γ 1)
    (e : Twisted.Simplex X 1) : Γ :=
  if h : range (toMap e) ⊆ G.seam.nhdA then aV (ofMap (G.retractA.comp (inSet e h)))
  else if h : range (toMap e) ⊆ G.seam.nhdB then aW (ofMap (G.retractB.comp (inSet e h)))
  else 1

/-- On edges in the thickened second piece the glued value is that of the second cocycle. -/
theorem glueValue_of_subset_nhdB {aV : singularCochain V Γ 1} {aW : singularCochain W Γ 1}
    (hag : pullCochain iV aV = pullCochain iW aW) (e : Twisted.Simplex X 1)
    (h : range (toMap e) ⊆ G.seam.nhdB) :
    G.glueValue aV aW e = aW (ofMap (G.retractB.comp (inSet e h))) := by
  by_cases hA : range (toMap e) ⊆ G.seam.nhdA
  · obtain ⟨e', h1, h2⟩ := G.exists_seam_lift (toMap e) (fun t => hA (mem_range_self t))
      fun t => h (mem_range_self t)
    have hp := congrFun hag (ofMap e')
    rw [glueValue, dif_pos hA]
    convert hp using 2
    · exact ext_toMap fun t => by
        rw [toMap_ofMap]
        exact (h1 t).symm
    · exact ext_toMap fun t => by
        rw [toMap_ofMap]
        exact (h2 t).symm
  · rw [glueValue, dif_neg hA, dif_pos h]

/-- The glued values multiply on small triangles. -/
theorem glueValue_mul {aV : singularCochain V Γ 1} {aW : singularCochain W Γ 1}
    (hV : IsGroupCocycle aV) (hW : IsGroupCocycle aW)
    (hag : pullCochain iV aV = pullCochain iW aW) (τ : Twisted.Simplex X 2)
    (h : IsSmall {G.seam.nhdA, G.seam.nhdB} (toMap τ)) :
    G.glueValue aV aW ((TopCat.toSSet.obj (TopCat.of X)).δ 2 τ) *
      G.glueValue aV aW ((TopCat.toSSet.obj (TopCat.of X)).δ 0 τ) =
      G.glueValue aV aW ((TopCat.toSSet.obj (TopCat.of X)).δ 1 τ) := by
  obtain ⟨U, hU, hτ⟩ := h
  have hface : ∀ i : Fin 3, range (toMap ((TopCat.toSSet.obj (TopCat.of X)).δ i τ)) ⊆ U :=
    fun i => by
      rintro _ ⟨t, rfl⟩
      rw [SimplicialObject.δ_def, toMap_map_op_apply]
      exact hτ (mem_range_self _)
  rcases hU with rfl | rfl
  · simp only [glueValue, dif_pos (hface _)]
    convert isCocycle_of_isGroupCocycle hV (ofMap (G.retractA.comp (inSet τ hτ))) using 3 <;>
    · rw [← ofMap_toMap ((TopCat.toSSet.obj (TopCat.of V)).δ _ _)]
      refine congrArg ofMap (ContinuousMap.ext fun t => ?_)
      simp only [SimplicialObject.δ_def, toMap_map_op_apply, toMap_ofMap, ContinuousMap.comp_apply]
      exact congrArg G.retractA (Subtype.ext (by simp [inSet, toMap_map_op_apply]))
  · simp only [G.glueValue_of_subset_nhdB hag _ (hface _)]
    convert isCocycle_of_isGroupCocycle hW (ofMap (G.retractB.comp (inSet τ hτ))) using 3 <;>
    · rw [← ofMap_toMap ((TopCat.toSSet.obj (TopCat.of W)).δ _ _)]
      refine congrArg ofMap (ContinuousMap.ext fun t => ?_)
      simp only [SimplicialObject.δ_def, toMap_map_op_apply, toMap_ofMap, ContinuousMap.comp_apply]
      exact congrArg G.retractB (Subtype.ext (by simp [inSet, toMap_map_op_apply]))

/-- The first piece moves to its retraction inside itself. -/
def homotopyA : (ContinuousMap.id V).Homotopy
    (G.retractA.comp ⟨fun v => ⟨G.eA v, Or.inl (G.range_eA ▸ mem_range_self v)⟩,
      G.eA.continuous.subtype_mk _⟩) where
  toContinuousMap := liftThrough G.isEmbedding_eA
    (G.seam.flatten.comp ⟨fun p : unitInterval × V => ((p.1 : ℝ), G.eA p.2), by fun_prop⟩)
    fun p => G.range_eA.symm ▸ G.seam.flatten_mem_A _ (G.range_eA ▸ mem_range_self p.2)
  map_zero_left v := G.isEmbedding_eA.injective <| by
    refine (apply_liftThrough _ _ _ _).trans ?_
    exact G.seam.flatten_zero _
  map_one_left v := G.isEmbedding_eA.injective <| by
    refine (apply_liftThrough _ _ _ _).trans ?_
    exact (G.eA_retractA ⟨G.eA v, Or.inl (G.range_eA ▸ mem_range_self v)⟩).symm

/-- The second piece moves to its retraction inside itself. -/
def homotopyB : (ContinuousMap.id W).Homotopy
    (G.retractB.comp ⟨fun v => ⟨G.eB v, Or.inl (G.range_eB ▸ mem_range_self v)⟩,
      G.eB.continuous.subtype_mk _⟩) where
  toContinuousMap := liftThrough G.isEmbedding_eB
    (G.seam.flatten.comp ⟨fun p : unitInterval × W => ((p.1 : ℝ), G.eB p.2), by fun_prop⟩)
    fun p => G.range_eB.symm ▸ G.seam.flatten_mem_B _ (G.range_eB ▸ mem_range_self p.2)
  map_zero_left v := G.isEmbedding_eB.injective <| by
    refine (apply_liftThrough _ _ _ _).trans ?_
    exact G.seam.flatten_zero _
  map_one_left v := G.isEmbedding_eB.injective <| by
    refine (apply_liftThrough _ _ _ _).trans ?_
    exact (G.eB_retractB ⟨G.eB v, Or.inl (G.range_eB ▸ mem_range_self v)⟩).symm

/-- **The glued coefficient system.**  Cocycles on the two manifolds that agree on the loops of
the seam come, up to changes of trivialisation, from a cocycle on the glued manifold. -/
theorem exists_cocycle [PathConnectedSpace M] {aV : singularCochain V Γ 1}
    {aW : singularCochain W Γ 1} (hV : IsGroupCocycle aV) (hW : IsGroupCocycle aW) (x : M)
    (hloop : ∀ γ : Path x x, pullCochain iV aV (ofPath γ) = pullCochain iW aW (ofPath γ)) :
    ∃ (a : singularCochain X Γ 1) (uV : V → Γ) (uW : W → Γ), IsGroupCocycle a ∧
      pullCochain G.eA a = Twisted.gauge uV aV ∧ pullCochain G.eB a = Twisted.gauge uW aW := by
  classical
  obtain ⟨u, hu⟩ := (isCocycle_of_isGroupCocycle (isGroupCocycle_pullCochain hW iW))
    |>.exists_gauge_of_loops_eq (isCocycle_of_isGroupCocycle (isGroupCocycle_pullCochain hV iV)) x
      fun γ => (hloop γ).symm
  set U : W → Γ := Function.extend iW u fun _ => 1 with hU
  have hiW : Injective iW := fun y y' h => G.seam.isEmbedding_mid.injective <| by
    rw [← G.eB_comp, ContinuousMap.comp_apply, ContinuousMap.comp_apply, h]
  have hW' : IsGroupCocycle (Twisted.gauge U aW) := isGroupCocycle_gauge hW U
  have hag : pullCochain iV aV = pullCochain iW (Twisted.gauge U aW) := by
    rw [← hu]
    funext e
    show (u _)⁻¹ * _ * u _ = (U _)⁻¹ * _ * U _
    rw [hU]
    erw [hiW.extend_apply, hiW.extend_apply]
    rfl
  have hcov : ⋃ S ∈ ({G.seam.nhdA, G.seam.nhdB} : Set (Set X)), interior S = univ := by
    simp [G.seam.isOpen_nhdA.interior_eq, G.seam.isOpen_nhdB.interior_eq, G.seam.nhdA_union_nhdB]
  obtain ⟨a, ha, ha'⟩ := Twisted.exists_cocycle_of_small hcov (G.glueValue aV (Twisted.gauge U aW))
    fun τ hτ => G.glueValue_mul hV hW' hag τ hτ
  obtain ⟨uV, huV⟩ := (isCocycle_of_isGroupCocycle hV).exists_gauge_of_homotopy G.homotopyA
  obtain ⟨uW, huW⟩ := (isCocycle_of_isGroupCocycle hW').exists_gauge_of_homotopy G.homotopyB
  refine ⟨a, uV, fun w => U w * uW w, isGroupCocycle_of_isCocycle ha, ?_, ?_⟩
  · funext e
    have hsub : range (toMap ((TopCat.toSSet.map (TopCat.ofHom G.eA)).app (op ⦋1⦌) e)) ⊆
        G.seam.nhdA := by
      rintro _ ⟨t, rfl⟩
      exact Or.inl (G.range_eA ▸ mem_range_self _)
    show a _ = _
    rw [ha' _ ⟨_, mem_insert _ _, hsub⟩, glueValue, dif_pos hsub]
    have h := huV (toMap e)
    rw [ContinuousMap.id_comp, ofMap_toMap] at h
    exact h
  · funext e
    have hsub : range (toMap ((TopCat.toSSet.map (TopCat.ofHom G.eB)).app (op ⦋1⦌) e)) ⊆
        G.seam.nhdB := by
      rintro _ ⟨t, rfl⟩
      exact Or.inl (G.range_eB ▸ mem_range_self _)
    show a _ = _
    rw [ha' _ ⟨_, mem_insert_of_mem _ rfl, hsub⟩, G.glueValue_of_subset_nhdB hag _ hsub]
    have h := huW (toMap e)
    rw [ContinuousMap.id_comp, ofMap_toMap] at h
    refine h.trans ?_
    simp only [Twisted.gauge, mul_inv_rev, mul_assoc]

end Glued

end FarTopology.Rho
