/-
The lifted simplices of an aspherical space fill.
-/
import Canon.Lemmas.Covering.TransportCochain
import Canon.Lemmas.EilenbergMacLane.Faces
import Canon.Lemmas.EilenbergMacLane.Filling
import Canon.Lemmas.InfinityCat.Boundary
import Canon.Lemmas.StableMappingClass.Recon.Bundle.PathCover

/-!
# Lifted simplices fill

When the space is path connected and its higher homotopy groups vanish, the simplices with
classes of paths from the base point form a trivially fibrant simplicial set: the path cover is a
model of a contractible universal cover.

## Main results

* `StableMappingClass.Recon.trivialFibrations_toUnit_pathCover`.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open SingularSimplex (stdVertexPath)
open stdSimplex (faceInclusion exists_common_face exists_glue_faces exists_extend_boundary)
open SingularKan (map_succAbove_apply_self map_faceProj)

noncomputable section

namespace StableMappingClass.Recon

variable {Y : Type} [TopologicalSpace Y] {y₀ : Y}

namespace LiftedSimplex

variable {n : ℕ}

/-- A path in the simplex changes the classes by its image. -/
theorem exists_edge {d : SimplexCategoryᵒᵖ} (L : LiftedSimplex y₀ d) {s t : Simp d}
    (q : Path s t) {A B : Σ y : Y, Path.Homotopic.Quotient y₀ y} (hA : L.toFun s = A)
    (hB : L.toFun t = B) :
    ∃ γ : Path A.1 B.1, (∀ u, γ u = L.point (q u)) ∧
      B.2 = A.2.trans (Path.Homotopic.Quotient.mk γ) := by
  subst hA hB
  refine ⟨q.map L.point.continuous, fun _ => rfl, ?_⟩
  refine (L.compat s t).trans (congrArg _ ?_)
  rw [← eq_segClass (Path.Homotopic.Quotient.mk q)]
  rfl

/-- A class with its end point replaced by an equal one. -/
theorem sigma_cast {a b : Y} (h : a = b) (c : Path.Homotopic.Quotient y₀ b) :
    (⟨a, c.cast rfl h⟩ : Σ y : Y, Path.Homotopic.Quotient y₀ y) = ⟨b, c⟩ := by
  subst h
  rw [Path.Homotopic.Quotient.cast_rfl_rfl]

/-- The value of the lifted simplex with a given class at that point. -/
theorem ofClass_self {d : SimplexCategoryᵒᵖ} (σ : C(Simp d, Y)) (s : Simp d)
    (τ : Path.Homotopic.Quotient y₀ (σ s)) : (ofClass σ s τ).toFun s = ⟨σ s, τ⟩ := by
  refine Sigma.ext rfl (heq_of_eq ?_)
  show τ.trans ((segClass s s).map σ) = τ
  rw [← eq_segClass (Path.Homotopic.Quotient.refl s)]
  exact (congrArg τ.trans (show (Path.Homotopic.Quotient.refl s).map σ =
    Path.Homotopic.Quotient.refl (σ s) from congrArg Path.Homotopic.Quotient.mk
      (Path.ext rfl))).trans (Path.Homotopic.Quotient.trans_refl τ)

/-- A cast class followed by a cast class. -/
theorem sigma_cast_trans {a a' b b' : Y} (ha : a' = a) (hb : b' = b)
    (c : Path.Homotopic.Quotient y₀ a) (e : Path.Homotopic.Quotient a b) :
    (⟨b', (c.cast rfl ha).trans (e.cast ha hb)⟩ : Σ y : Y, Path.Homotopic.Quotient y₀ y) =
      ⟨b, c.trans e⟩ := by
  subst ha hb
  simp

/-- The two sides of a triangle of classes have the class of the third. -/
theorem homotopic_of_classes {a b c : Y} {p : Path.Homotopic.Quotient y₀ a}
    {q : Path.Homotopic.Quotient y₀ b} {r : Path.Homotopic.Quotient y₀ c} {γ : Path a b}
    {γ' : Path b c} {γ'' : Path a c} (hq : q = p.trans (.mk γ)) (hr : r = q.trans (.mk γ'))
    (hr' : r = p.trans (.mk γ'')) : (γ.trans γ').Homotopic γ'' := by
  refine Path.Homotopic.Quotient.eq.1 ?_
  have h := congrArg (Path.Homotopic.Quotient.trans p.symm) (hr.symm.trans hr')
  rw [hq, Path.Homotopic.Quotient.trans_assoc, ← Path.Homotopic.Quotient.trans_assoc p.symm,
    ← Path.Homotopic.Quotient.trans_assoc p.symm, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.refl_trans, Path.Homotopic.Quotient.refl_trans,
    ← Path.Homotopic.Quotient.mk_trans] at h
  exact h

/-- The lifted simplices on the faces of a boundary agree where they meet. -/
theorem toFun_face_eq {s : (∂Δ[n + 1] : SSet.{0}) ⟶ PathCover y₀} {i j : Fin (n + 2)}
    {y y' : stdSimplex ℝ (Fin (n + 1))}
    (h : stdSimplex.map i.succAbove y = stdSimplex.map j.succAbove y') :
    (SSet.yonedaEquiv (SSet.boundary.ι i ≫ s) : LiftedSimplex y₀ (op ⦋n⦌)).toFun y =
      (SSet.yonedaEquiv (SSet.boundary.ι j ≫ s) : LiftedSimplex y₀ (op ⦋n⦌)).toFun y' := by
  rcases eq_or_ne i j with rfl | hij
  · rw [stdSimplex.map_injective_of_injective Fin.succAbove_right_injective h]
  rcases n with _ | m
  · exact absurd (stdSimplex.eq_of_map_succAbove_eq_zero h) hij
  obtain ⟨a, b, z, hfun, rfl, rfl⟩ := exists_common_face hij h
  have e : (SSet.stdSimplex.δ a ≫ SSet.boundary.ι i : (Δ[m] : SSet.{0}) ⟶ _) =
      SSet.stdSimplex.δ b ≫ SSet.boundary.ι j := by
    rw [← cancel_mono (∂Δ[m + 2] : (Δ[m + 2] : SSet.{0}).Subcomplex).ι, Category.assoc,
      Category.assoc, SSet.boundary.ι_ι, SSet.boundary.ι_ι]
    show SSet.stdSimplex.map (SimplexCategory.δ a) ≫ SSet.stdSimplex.map (SimplexCategory.δ i) =
      SSet.stdSimplex.map (SimplexCategory.δ b) ≫ SSet.stdSimplex.map (SimplexCategory.δ j)
    have hδ : SimplexCategory.δ a ≫ SimplexCategory.δ i =
        SimplexCategory.δ b ≫ SimplexCategory.δ j :=
      SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ hfun)
    exact (SSet.stdSimplex.map_comp _ _).symm.trans
      ((congrArg SSet.stdSimplex.map hδ).trans (SSet.stdSimplex.map_comp _ _))
  have e' : (PathCover y₀).δ a (SSet.yonedaEquiv (SSet.boundary.ι i ≫ s)) =
      (PathCover y₀).δ b (SSet.yonedaEquiv (SSet.boundary.ι j ≫ s)) := by
    rw [← InfinityCat.yonedaEquiv_δ_comp, ← InfinityCat.yonedaEquiv_δ_comp, ← Category.assoc, e,
      Category.assoc]
  exact congrArg (fun L : LiftedSimplex y₀ (op ⦋m⦌) => L.toFun z) e'

end LiftedSimplex

open LiftedSimplex in
/-- **The lifted simplices of an aspherical space fill.** -/
theorem trivialFibrations_toUnit_pathCover [PathConnectedSpace Y]
    (hπ : ∀ (y : Y) (n : ℕ), 2 ≤ n → Subsingleton (HomotopyGroup (Fin n) Y y)) :
    SSet.trivialFibrations (toUnit (PathCover y₀)) := by
  rw [SSet.trivialFibrations_toUnit_iff_boundary]
  intro n s
  rcases n with _ | n
  · exact ⟨SSet.yonedaEquiv.symm (ofClass (.const _ y₀) (stdSimplex.vertex 0)
      (Path.Homotopic.Quotient.refl y₀) : LiftedSimplex y₀ (op ⦋0⦌)), SSet.boundary.hom_ext₀⟩
  let L : Fin (n + 2) → LiftedSimplex y₀ (op ⦋n⦌) := fun i =>
    SSet.yonedaEquiv (SSet.boundary.ι i ≫ s)
  -- it is enough to find a simplex with the given values at the vertices and points on the faces
  suffices h : ∃ (g : C(Simp (op ⦋n + 1⦌), Y)) (L' : LiftedSimplex y₀ (op ⦋n + 1⦌)),
      L'.point = g ∧ (∀ i y, g (stdSimplex.map (Fin.succAbove i) y) = (L i).point y) ∧
      ∀ i, ∃ y, L'.toFun (stdSimplex.map (Fin.succAbove i) y) = (L i).toFun y by
    obtain ⟨g, L', hg, hp, hc⟩ := h
    refine ⟨SSet.yonedaEquiv.symm L', (InfinityCat.boundary_ι_comp_eq_iff _ _).2 fun i => ?_⟩
    refine (congrArg ((PathCover y₀).δ i) (Equiv.apply_symm_apply _ L')).trans ?_
    obtain ⟨y, hy⟩ := hc i
    refine LiftedSimplex.ext_of_eq y (ContinuousMap.ext fun z => ?_) hy
    exact (DFunLike.congr_fun hg _).trans (hp i z)
  rcases n with _ | m
  · -- a segment
    let v : stdSimplex ℝ (Fin 1) := stdSimplex.vertex 0
    let γ₀ : Path.Homotopic.Quotient ((L 1).point v) ((L 0).point v) :=
      ((L 1).cls v).symm.trans ((L 0).cls v)
    obtain ⟨γ, hγ⟩ := Path.Homotopic.Quotient.mk_surjective γ₀
    let σ : C(Simp (op ⦋1⦌), Y) := γ.toContinuousMap.comp
      ⟨stdSimplexHomeomorphUnitInterval, stdSimplexHomeomorphUnitInterval.continuous⟩
    have h0 : ∀ i : Fin 2, stdSimplex.map i.succAbove v = stdSimplex.vertex (i.succAbove 0) :=
      fun i => stdSimplex.map_vertex ..
    let p : Path (stdSimplex.vertex 0 : Simp (op ⦋1⦌)) (stdSimplex.vertex 1) :=
      stdVertexPath 0 1
    have hp : ∀ u, σ (p u) = γ u := fun u => by
      show γ (stdSimplexHomeomorphUnitInterval (stdSimplex.map ![0, 1] _)) = γ u
      rw [show (![0, 1] : Fin 2 → Fin 2) = id from funext fun i => by fin_cases i <;> rfl,
        stdSimplex.map_id_apply, Homeomorph.apply_symm_apply]
    have hs : σ (stdSimplex.vertex 0) = (L 1).point v :=
      (congrArg σ p.source.symm).trans ((hp 0).trans γ.source)
    have ht : σ (stdSimplex.vertex 1) = (L 0).point v :=
      (congrArg σ p.target.symm).trans ((hp 1).trans γ.target)
    let L' : LiftedSimplex y₀ (op ⦋1⦌) :=
      ofClass σ (stdSimplex.vertex 0) (((L 1).cls v).cast rfl hs)
    refine ⟨σ, L', rfl, fun i y => ?_, fun i => ⟨v, ?_⟩⟩
    · obtain rfl : y = v := Subsingleton.elim _ _
      rw [h0 i]
      fin_cases i
      · exact ht
      · exact hs
    · rw [h0 i]
      fin_cases i
      · have e : (segClass (stdSimplex.vertex 0 : Simp (op ⦋1⦌)) (stdSimplex.vertex 1)).map σ =
            γ₀.cast hs ht := by
          rw [← eq_segClass (Path.Homotopic.Quotient.mk p), ← hγ]
          exact congrArg Path.Homotopic.Quotient.mk (Path.ext (funext hp))
        show (⟨σ (stdSimplex.vertex 1), (((L 1).cls v).cast rfl hs).trans
          ((segClass (stdSimplex.vertex 0 : Simp (op ⦋1⦌)) (stdSimplex.vertex 1)).map σ)⟩ :
            Σ y : Y, Path.Homotopic.Quotient y₀ y) = ⟨(L 0).point v, (L 0).cls v⟩
        rw [e, sigma_cast_trans hs ht]
        simp only [γ₀, ← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
          Path.Homotopic.Quotient.refl_trans]
      · exact (ofClass_self σ _ _).trans (sigma_cast hs ((L 1).cls v))
  -- higher dimensions: glue the faces and extend
  have hagree : ∀ i j (y y' : stdSimplex ℝ (Fin (m + 2))),
      stdSimplex.map (i : Fin (m + 3)).succAbove y =
        stdSimplex.map (j : Fin (m + 3)).succAbove y' → (L i).toFun y = (L j).toFun y' :=
    fun i j y y' h => toFun_face_eq h
  obtain ⟨f, hf⟩ := exists_glue_faces (fun i => (L i).point)
    fun i j y y' h => congrArg Sigma.fst (hagree i j y y' h)
  obtain ⟨g, hg⟩ : ∃ g : C(stdSimplex ℝ (Fin (m + 3)), Y), ∀ i y,
      g (stdSimplex.map (Fin.succAbove i) y) = (L i).point y := by
    rcases m with _ | m
    · let A : Fin 3 → Σ y : Y, Path.Homotopic.Quotient y₀ y :=
        ![(L 2).toFun (stdSimplex.vertex 0), (L 2).toFun (stdSimplex.vertex 1),
          (L 1).toFun (stdSimplex.vertex 1)]
      have hA : ∀ (i : Fin 3) (a : Fin 2), (L i).toFun (stdSimplex.vertex a) = A (i.succAbove a) :=
        fun i a => by
          fin_cases i <;> fin_cases a <;> refine hagree _ _ _ _ ?_ <;>
            rw [stdSimplex.map_vertex, stdSimplex.map_vertex] <;> rfl
      obtain ⟨γ₂, hγ₂, hc₂⟩ := (L 2).exists_edge (stdVertexPath (0 : Fin 2) 1) (hA 2 0) (hA 2 1)
      obtain ⟨γ₀, hγ₀, hc₀⟩ := (L 0).exists_edge (stdVertexPath (0 : Fin 2) 1) (hA 0 0) (hA 0 1)
      obtain ⟨γ₁, hγ₁, hc₁⟩ := (L 1).exists_edge (stdVertexPath (0 : Fin 2) 1) (hA 1 0) (hA 1 1)
      obtain ⟨g, hg⟩ := Path.Homotopic.exists_triangle (homotopic_of_classes hc₂ hc₀ hc₁)
      have hy : ∀ (y : stdSimplex ℝ (Fin 2)),
          stdVertexPath (0 : Fin 2) 1 ⟨y 1, SingularSimplex.coord_one_mem y⟩ = y := fun y => by
        show stdSimplex.map ![0, 1] (stdSimplexHomeomorphUnitInterval.symm _) = y
        rw [show (![0, 1] : Fin 2 → Fin 2) = id from funext fun i => by fin_cases i <;> rfl,
          stdSimplex.map_id_apply, Homeomorph.symm_apply_eq]
        rfl
      refine ⟨g, fun i y => ?_⟩
      obtain ⟨h2, h0, h1⟩ := hg y
      fin_cases i
      · exact h0.trans ((hγ₀ _).trans (congrArg (L 0).point (hy y)))
      · exact h1.trans ((hγ₁ _).trans (congrArg (L 1).point (hy y)))
      · exact h2.trans ((hγ₂ _).trans (congrArg (L 2).point (hy y)))
    · obtain ⟨g, hg⟩ := exists_extend_boundary (k := m + 2) (by omega)
        (fun x => hπ x (m + 2) (by omega)) f
      exact ⟨g, fun i y => (hg ⟨faceInclusion i y, i, map_succAbove_apply_self i y⟩).trans (hf i y)⟩
  let v : stdSimplex ℝ (Fin (m + 3)) := stdSimplex.map (Fin.succAbove 2) (stdSimplex.vertex 0)
  let L' : LiftedSimplex y₀ (op ⦋m + 2⦌) :=
    ofClass g v (((L 2).cls (stdSimplex.vertex 0)).cast rfl (hg 2 _))
  have key : ∀ i y, L'.toFun (stdSimplex.map (Fin.succAbove i) y) = (L i).toFun y →
      ∀ y', L'.toFun (stdSimplex.map (Fin.succAbove i) y') = (L i).toFun y' := fun i y hy y' =>
    congrArg (fun M : LiftedSimplex y₀ (op ⦋m + 1⦌) => M.toFun y')
      (LiftedSimplex.ext_of_eq (L := L'.comp (SimplexCategory.δ i).op) (L' := L i) y
        (ContinuousMap.ext fun z => hg i z) hy)
  have h2 : L'.toFun v = (L 2).toFun (stdSimplex.vertex 0) :=
    (ofClass_self (d := op ⦋m + 2⦌) g v _).trans (sigma_cast (hg 2 _) ((L 2).cls _))
  refine ⟨g, L', rfl, hg, fun i => ?_⟩
  by_cases hi : i = 0
  · subst hi
    refine ⟨stdSimplex.vertex 0, ?_⟩
    have he : stdSimplex.map (Fin.succAbove (0 : Fin (m + 3))) (stdSimplex.vertex (S := ℝ) 0) =
        stdSimplex.map (Fin.succAbove 2) (stdSimplex.vertex 1) := by
      rw [stdSimplex.map_vertex, stdSimplex.map_vertex]
      rfl
    rw [he, key 2 _ h2, hagree 0 2 _ _ he]
  · refine ⟨stdSimplex.vertex 0, ?_⟩
    have he : stdSimplex.map (Fin.succAbove i) (stdSimplex.vertex (S := ℝ) 0) = v := by
      show _ = stdSimplex.map _ _
      rw [stdSimplex.map_vertex, stdSimplex.map_vertex, Fin.succAbove_ne_zero_zero hi,
        Fin.succAbove_ne_zero_zero (a := (2 : Fin (m + 3)))]
      exact fun h => absurd (congrArg Fin.val h)
        (by simp [Nat.mod_eq_of_lt (show 2 < m + 3 by omega)])
    rw [he, h2, hagree i 2 _ _ he]

end StableMappingClass.Recon
