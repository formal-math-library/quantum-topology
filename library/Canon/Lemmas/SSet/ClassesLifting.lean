import Canon.Lemmas.HigherCat.LoopCriterion
import Canon.Lemmas.SSet.Subtraction

/-!
# Lifting boundaries along fibrations that are bijective on classes of spheres

A Kan fibration that is bijective on homotopy classes of maps from the spheres of dimension at most
`n`, not assumed to have base points, lifts the boundaries of the simplices of dimension at most
`n` if its base has a subtraction up to homotopy.

## Main results

* `SSet.hasLiftingProperty_boundary_of_bijective`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
  HomotopicalAlgebra SSet.modelCategoryQuillen

noncomputable section

namespace SSet

variable {E B : SSet.{u}}

/-- A map from the first horn to a Kan complex is homotopic to a constant map. -/
theorem exists_mk_eq_mk_const_of_horn [KanComplex E] {m : ℕ}
    (g : (Λ[m + 1, 0] : SSet.{u}) ⟶ E) :
    ∃ a : E _⦋0⦌, HomotopyClass.mk g = HomotopyClass.mk (const a) := by
  obtain ⟨G, rfl⟩ := KanComplex.hornFilling g
  have e := HomotopyClass.mk_comp_congr_right (Λ[m + 1, 0] : (Δ[m + 1] : SSet.{u}).Subcomplex).ι
    (HomotopyClass.mk_eq_of_homotopy (firstVertexHomotopy G)).symm
  rw [comp_const] at e
  exact ⟨_, e⟩

/-- A map on the first horn and a simplex that agree on the boundary of the first face give a map
on the boundary. -/
theorem exists_boundary_of_horn {n : ℕ} (g : (Λ[n + 1, 0] : SSet.{u}) ⟶ B) (v : Δ[n] ⟶ B)
    (h : ∀ {d : SimplexCategoryᵒᵖ} (b : (∂Δ[n] : SSet.{u}).obj d),
      g.app d ⟨_, δ_zero_mem_horn b⟩ = v.app d b.1) :
    ∃ q : (∂Δ[n + 1] : SSet.{u}) ⟶ B, boundary.ι 0 ≫ q = v ∧
      ∀ {d : SimplexCategoryᵒᵖ} (x : (∂Δ[n + 1] : SSet.{u}).obj d)
        (hx : x.1 ∈ (Λ[n + 1, 0] : (Δ[n + 1] : SSet.{u}).Subcomplex).obj d),
          q.app d x = g.app d ⟨x.1, hx⟩ := by
  have h' : ∀ (d : SimplexCategoryᵒᵖ) (b : (∂Δ[n] : SSet.{u}).obj d) (z : (Δ[0] : SSet.{u}).obj d),
      (fst _ _ ≫ g).app d (⟨_, δ_zero_mem_horn b⟩, z) = (fst _ _ ≫ v).app d (b.1, z) :=
    fun _ b _ => h b
  refine ⟨lift (𝟙 _) (const (stdSimplex.obj₀Equiv.symm 0)) ≫
    glueFirstFace (fst _ Δ[0] ≫ g) (fst _ _ ≫ v) h', ?_, fun x hx =>
      glueFirstFace_horn _ _ h' x hx _⟩
  ext d x
  let x' : (∂Δ[n + 1] : SSet.{u}).obj d := (boundary.ι (0 : Fin (n + 2))).app d x
  have hσ : (SSet.stdSimplex.{u}.map (SimplexCategory.σ (0 : Fin (n + 1)))).app d x'.1 = x :=
    congrArg (fun φ => φ.app d x) ((SSet.stdSimplex.map_comp _ _).symm.trans
      ((congrArg SSet.stdSimplex.map SimplexCategory.δ_comp_σ_self).trans
        (SSet.stdSimplex.map_id _)))
  by_cases hx : x'.1 ∈ (Λ[n + 1, 0] : (Δ[n + 1] : SSet.{u}).Subcomplex).obj d
  · have hb : x ∈ (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).obj d := fun hs =>
      hx (Set.eq_univ_iff_forall.2 fun j => by
        rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j, rfl⟩
        · exact Or.inr rfl
        · obtain ⟨i, hi⟩ := hs j
          exact Or.inl ⟨i, (asOrderHom_δ_zero x i).trans (congrArg Fin.succ hi)⟩)
    exact (glueFirstFace_horn _ _ h' x' hx _).trans (h ⟨x, hb⟩)
  · exact (glueFirstFace_face _ _ h' x' hx _).trans (congrArg (v.app d) hσ)

/-- A Kan fibration lifts the boundary of a simplex of positive dimension when it is injective on
classes of maps from this boundary and surjective on those from the next one, provided that the
base has a subtraction. -/
theorem exists_lift_of_classes [KanComplex E] [KanComplex B] (r : E ⟶ B) [Fibration r]
    (hB : HasSubtraction B) {m : ℕ}
    (hi : Function.Injective (HomotopyClass.postcomp (∂Δ[m + 1] : SSet.{u}) r))
    (hs : Function.Surjective (HomotopyClass.postcomp (∂Δ[m + 2] : SSet.{u}) r))
    (u : (∂Δ[m + 1] : SSet.{u}) ⟶ E) (v : Δ[m + 1] ⟶ B)
    (h : u ≫ r = (∂Δ[m + 1] : (Δ[m + 1] : SSet.{u}).Subcomplex).ι ≫ v) :
    ∃ w : Δ[m + 1] ⟶ E, (∂Δ[m + 1] : (Δ[m + 1] : SSet.{u}).Subcomplex).ι ≫ w = u ∧ w ≫ r = v := by
  let D : (Δ[m + 1] : SSet.{u}).Subcomplex := ∂Δ[m + 1]
  let D' : (Δ[m + 2] : SSet.{u}).Subcomplex := ∂Δ[m + 2]
  let Λ : (Δ[m + 2] : SSet.{u}).Subcomplex := Λ[m + 2, 0]
  -- the map on the boundary extends
  let z₀ : (∂Δ[m + 1] : SSet.{u}) _⦋0⦌ := ⟨stdSimplex.obj₀Equiv.symm 0, fun h => by
    obtain ⟨i, hi⟩ := h 1
    exact absurd hi (by change (0 : Fin (m + 2)) ≠ 1; simp)⟩
  have hu : HomotopyClass.mk u = HomotopyClass.mk (const (u.app _ z₀)) := by
    refine hi ?_
    have hv := (HomotopyClass.mk_comp_congr_right D.ι
      (HomotopyClass.mk_eq_of_homotopy (firstVertexHomotopy v))).symm
    rw [comp_const] at hv
    refine (congrArg HomotopyClass.mk h).trans (hv.trans (congrArg HomotopyClass.mk ?_))
    rw [const_comp]
    exact congrArg const (congrArg (fun φ => φ.app _ z₀) h).symm
  obtain ⟨w₀, hw₀⟩ := (exists_extension_iff_of_eqvGen_homotopy D.ι
    (HomotopyClass.mk_eq_mk_iff.1 hu)).2 ⟨const (u.app _ z₀), comp_const _ _⟩
  -- the map on the next boundary with this extension on the horn and `v` on the first face
  let P : Δ[m + 2] ⟶ E := SSet.stdSimplex.map (SimplexCategory.σ 0) ≫ w₀
  have hP : ∀ {d : SimplexCategoryᵒᵖ} (b : (∂Δ[m + 1] : SSet.{u}).obj d),
      P.app d ((stdSimplex.δ (0 : Fin (m + 3))).app d b.1) = u.app d b := fun {d} b => by
    have e : stdSimplex.δ 0 ≫ P = w₀ := by
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ w₀) ?_).trans (Category.id_comp _))
      exact (SSet.stdSimplex.map_comp _ _).symm.trans ((congrArg SSet.stdSimplex.map
        SimplexCategory.δ_comp_σ_self).trans (SSet.stdSimplex.map_id _))
    exact (congrArg (fun φ => φ.app d b.1) e).trans (congrArg (fun φ => φ.app d b) hw₀)
  obtain ⟨q, hqv, hqΛ⟩ := exists_boundary_of_horn (Λ.ι ≫ P ≫ r) v fun {d} b =>
    (congrArg (r.app d) (hP b)).trans (congrArg (fun φ => φ.app d b) h)
  -- it comes from a map to `E` with this extension on the horn
  obtain ⟨c, hc⟩ := hs (HomotopyClass.mk q)
  obtain ⟨α, rfl⟩ := HomotopyClass.mk_surjective c
  let i : (Λ : SSet.{u}) ⟶ D' := Subcomplex.homOfLE fun d x hx hs =>
    hx (Set.eq_univ_iff_forall.2 fun j => Or.inl (hs j))
  have : Mono i := mono_of_mono_fac (show i ≫ D'.ι = Λ.ι from rfl)
  have hiq : i ≫ q = (Λ.ι ≫ P) ≫ r := by
    ext d x
    exact hqΛ (i.app d x) x.2
  obtain ⟨a, ha⟩ := exists_mk_eq_mk_const_of_horn (i ≫ α)
  obtain ⟨b, hb⟩ := exists_mk_eq_mk_const_of_horn (Λ.ι ≫ P)
  have hab : HomotopyClass.mk (i ≫ α) = HomotopyClass.mk (Λ.ι ≫ P) := by
    have e₁ := HomotopyClass.mk_comp_congr_right i hc
    have e₂ := HomotopyClass.mk_comp_congr_left ha r
    have e₃ := HomotopyClass.mk_comp_congr_left hb r
    rw [hiq] at e₁
    have e₄ := HomotopyClass.mk_comp_congr_right (D.ι ≫ horn.ι 0 1 (by simp))
      (e₂.symm.trans (e₁.trans e₃))
    simp only [const_comp, comp_const] at e₄
    have e₅ := HomotopyClass.mk_comp_congr_right (const z₀ : (Λ : SSet.{u}) ⟶ D)
      (@hi (HomotopyClass.mk (const a)) (HomotopyClass.mk (const b)) (by
        rwa [HomotopyClass.postcomp_mk, HomotopyClass.postcomp_mk, const_comp, const_comp]))
    rw [comp_const, comp_const] at e₅
    exact ha.trans (e₅.trans hb.symm)
  obtain ⟨H⟩ := nonempty_homotopy_of_mk_eq hab
  obtain ⟨α', hα', ⟨H'⟩⟩ := exists_homotopy_extension_of_mono i α H
  -- the two maps to `B` are homotopic relative to the horn, so `v` is one end of a path that lifts
  obtain ⟨Φ, hΦ₀, hΦ₁, hΦ⟩ := exists_homotopy_rel_face hB (p := α' ≫ r) (q := q)
    ((HomotopyClass.mk_comp_congr_left (HomotopyClass.mk_eq_of_homotopy H').symm r).trans hc)
    fun d x hx => (congrArg (fun φ => r.app d (φ.app d ⟨x.1, hx⟩)) hα').trans (hqΛ x hx).symm
  have hu' : D.ι ≫ boundary.ι 0 ≫ α' = u := by
    ext d x
    exact (congrArg (fun φ => φ.app d ⟨_, δ_zero_mem_horn x⟩) hα').trans (hP x)
  obtain ⟨L, hLr, hLu, -⟩ := (leftFibrations_of_fibration r).exists_homotopy_lift D.ι Φ
    (fst _ _ ≫ u) (boundary.ι 0 ≫ α') (by rw [hΦ, Category.assoc, ← hu']; rfl) hΦ₀.symm
    (by rw [hu', ι₀_fst_assoc])
  refine ⟨ι₁ ≫ L, ?_, by rw [Category.assoc, hLr, hΦ₁, hqv]⟩
  rw [← Category.assoc, ← ι₁_comp, Category.assoc, hLu, ι₁_fst_assoc]

/-- A Kan fibration that is surjective on classes of maps from a nonempty simplicial set is
surjective on vertices. -/
theorem surjective_app_zero_of_classes [KanComplex B] (r : E ⟶ B) [Fibration r] {K : SSet.{u}}
    (x : K _⦋0⦌) (hs : Function.Surjective (HomotopyClass.postcomp K r)) :
    Function.Surjective (r.app (op ⦋0⦌)) := by
  intro b
  obtain ⟨c, hc⟩ := hs (HomotopyClass.mk (const b))
  obtain ⟨α, rfl⟩ := HomotopyClass.mk_surjective c
  obtain ⟨H⟩ := nonempty_homotopy_of_mk_eq hc
  obtain ⟨L, hL, -⟩ := (leftFibrations_of_fibration r).exists_homotopy_lift
    (⊥ : K.Subcomplex).ι H.h (fst _ _ ≫ (⊥ : K.Subcomplex).ι ≫ α) α
    (by ext _ ⟨⟨_, hx⟩, _⟩; exact hx.elim) H.h₀.symm (by rw [ι₀_fst_assoc])
  refine ⟨(ι₁ ≫ L).app _ x, (congrArg (fun φ => (ι₁ ≫ φ).app _ x) hL).trans ?_⟩
  exact (congrArg (fun φ => φ.app _ x) H.h₁).trans (const_app_vertex b x)

/-- **Connected fibrations lift boundaries.** -/
theorem hasLiftingProperty_boundary_of_bijective [KanComplex E] [KanComplex B] (r : E ⟶ B)
    [Fibration r] (hB : HasSubtraction B) {n : ℕ}
    (h : ∀ i ≤ n, Function.Bijective (HomotopyClass.postcomp (∂Δ[i + 1] : SSet.{u}) r)) {i : ℕ}
    (hi : i ≤ n) : HasLiftingProperty (∂Δ[i] : (Δ[i] : SSet.{u}).Subcomplex).ι r := by
  refine ⟨fun {u v} sq => ?_⟩
  cases i with
  | zero =>
    let x : (∂Δ[1] : SSet.{u}) _⦋0⦌ :=
      (boundary.ι (0 : Fin 2)).app _ (stdSimplex.obj₀Equiv.symm (0 : Fin 1))
    obtain ⟨e, he⟩ := surjective_app_zero_of_classes r x (h 0 hi).2 (yonedaEquiv v)
    refine ⟨⟨{ l := const e, fac_left := ?_, fac_right := ?_ }⟩⟩
    · ext
    · rw [const_comp, he, ← yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
  | succ m =>
    obtain ⟨w, hw, hwr⟩ := exists_lift_of_classes r hB (h m (by omega)).1 (h (m + 1) hi).2 u v sq.w
    exact ⟨⟨{ l := w, fac_left := hw, fac_right := hwr }⟩⟩

end SSet
