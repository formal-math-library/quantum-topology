import Canon.Models.NervePushout
import Canon.Models.NerveFiberCone

universe u

noncomputable section

namespace NerveFiberLegs

open CategoryTheory Limits Simplicial SSet MonoidalCategory
  CartesianMonoidalCategory MonoidalClosed Opposite SimplicialCategory NervePushout

variable {C : Type u} [SmallCategory C] {K : SSet.{u}} {p : K ⟶ nerve C}

/-- The legs of an `n`-simplex of the cone space, a map `Δ¹ × (K × Δⁿ) ⟶ N C` (the first `Δ¹`
the cone direction, `0` the apex). -/
def coneSimplexLegs {n : ℕ} (e : (coneSpace p) _⦋n⦌) :
    (Δ[1] : SSet.{u}) ⊗ (K ⊗ Δ[n]) ⟶ nerve C :=
  (expSHom Δ[1] (nerve C)).Φ ((expIhom K _).Φ
    (SSet.yonedaEquiv.symm ((pullback.fst _ _ : coneSpace p ⟶ _).app _ e)))

/-- The legs of a face are the restricted legs. -/
theorem coneSimplexLegs_map {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) (e : (coneSpace p) _⦋n⦌) :
    coneSimplexLegs ((coneSpace p).map f.op e) =
      (Δ[1] : SSet.{u}) ◁ (K ◁ SSet.stdSimplex.map f) ≫ coneSimplexLegs e := by
  rw [coneSimplexLegs, coneSimplexLegs, ← (expSHom Δ[1] _).nat, ← (expIhom K _).nat,
    SSet.yonedaEquiv_symm_naturality_left, NatTrans.naturality_apply]

/-- The pullback condition of a simplex of the cone space. -/
theorem coneSimplexLegs_cond {n : ℕ} (e : (coneSpace p) _⦋n⦌) :
    SSet.yonedaEquiv.symm ((pullback.fst _ _ : coneSpace p ⟶ _).app _ e) ≫
        lift ((ihom K).map ((nerve C).evVertex 0)) ((ihom K).map ((nerve C).evVertex 1)) =
      SSet.yonedaEquiv.symm ((pullback.snd _ _ : coneSpace p ⟶ _).app _ e) ≫
        lift (curry (snd K (nerve C) ≫ (nerve C).toEHomStdSimplexZero))
          (const (diagramVertex (p ≫ (nerve C).toEHomStdSimplexZero))) := by
  rw [yonedaEquiv_symm_app_eq, yonedaEquiv_symm_app_eq, Category.assoc, Category.assoc,
    pullback.condition]

/-- The faces `{v} × K × Δⁿ` of the legs are read off the pullback condition. -/
theorem coneSimplexLegs_face {n : ℕ} (e : (coneSpace p) _⦋n⦌) (v : Fin 2) :
    ((const (stdSimplex.obj₀Equiv.symm v : (Δ[1] : SSet.{u}) _⦋0⦌) :
      (Δ[0] : SSet.{u}) ⟶ Δ[1]) ▷ (K ⊗ Δ[n])) ≫ coneSimplexLegs e =
      (expSHom Δ[0] (nerve C)).Φ ((expIhom K _).Φ
        (SSet.yonedaEquiv.symm ((pullback.fst _ _ : coneSpace p ⟶ _).app _ e) ≫
          (ihom K).map ((nerve C).evVertex v))) := by
  rw [uncurry_comp_map, expSHom_evVertex]
  rfl

/-- Any two simplices of the cone space have the same legs at the diagram end `1`. -/
theorem coneSimplexLegs_face_one {n : ℕ} (e e' : (coneSpace p) _⦋n⦌) :
    ((const (stdSimplex.obj₀Equiv.symm 1 : (Δ[1] : SSet.{u}) _⦋0⦌) :
      (Δ[0] : SSet.{u}) ⟶ Δ[1]) ▷ (K ⊗ Δ[n])) ≫ coneSimplexLegs e =
      ((const (stdSimplex.obj₀Equiv.symm 1 : (Δ[1] : SSet.{u}) _⦋0⦌) :
      (Δ[0] : SSet.{u}) ⟶ Δ[1]) ▷ (K ⊗ Δ[n])) ≫ coneSimplexLegs e' := by
  rw [coneSimplexLegs_face, coneSimplexLegs_face]
  have h := congrArg (· ≫ snd _ _) (coneSimplexLegs_cond e)
  have h' := congrArg (· ≫ snd _ _) (coneSimplexLegs_cond e')
  simp only [Category.assoc, lift_snd, comp_const] at h h'
  rw [h, h']

/-- Two simplices of the cone space with the same apex have the same legs at the apex end. -/
theorem coneSimplexLegs_face_zero {n : ℕ} (e e' : (coneSpace p) _⦋n⦌)
    (h : (pullback.snd _ _ : coneSpace p ⟶ _).app _ e =
      (pullback.snd _ _ : coneSpace p ⟶ _).app _ e') :
    ((const (stdSimplex.obj₀Equiv.symm 0 : (Δ[1] : SSet.{u}) _⦋0⦌) :
      (Δ[0] : SSet.{u}) ⟶ Δ[1]) ▷ (K ⊗ Δ[n])) ≫ coneSimplexLegs e =
      ((const (stdSimplex.obj₀Equiv.symm 0 : (Δ[1] : SSet.{u}) _⦋0⦌) :
      (Δ[0] : SSet.{u}) ⟶ Δ[1]) ▷ (K ⊗ Δ[n])) ≫ coneSimplexLegs e' := by
  rw [coneSimplexLegs_face, coneSimplexLegs_face]
  have h₁ := congrArg (· ≫ fst _ _) (coneSimplexLegs_cond e)
  have h₁' := congrArg (· ≫ fst _ _) (coneSimplexLegs_cond e')
  simp only [Category.assoc, lift_fst] at h₁ h₁'
  rw [h₁, h₁', h]

/-- Two edges `d ⟶ c` of the cone space of a diagram in a nerve with the same apex edge are
equal. -/
theorem coneSpace_edge_ext {c d : (coneSpace p) _⦋0⦌} (E E' : (coneSpace p).Edge d c)
    (h : (pullback.snd _ _ : coneSpace p ⟶ _).app _ E.edge =
      (pullback.snd _ _ : coneSpace p ⟶ _).app _ E'.edge) : E = E' := by
  have hends (i : Fin 2) :
      (Δ[1] : SSet.{u}) ◁ (K ◁ SSet.stdSimplex.map (SimplexCategory.δ i)) ≫
          coneSimplexLegs E.edge =
        (Δ[1] : SSet.{u}) ◁ (K ◁ SSet.stdSimplex.map (SimplexCategory.δ i)) ≫
          coneSimplexLegs E'.edge := by
    rw [← coneSimplexLegs_map, ← coneSimplexLegs_map]
    fin_cases i
    · exact congrArg coneSimplexLegs (E.tgt_eq.trans E'.tgt_eq.symm)
    · exact congrArg coneSimplexLegs (E.src_eq.trans E'.src_eq.symm)
  have hG : coneSimplexLegs E.edge = coneSimplexLegs E'.edge := by
    apply nerve_hom_ext_faces
    · intro v k b
      obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
      let t : (Δ[0] : SSet.{u}) _⦋1⦌ := (Δ[0] : SSet.{u}).σ 0 (stdSimplex.obj₀Equiv.symm 0)
      have key : ∀ G : (Δ[1] : SSet.{u}) ⊗ (K ⊗ Δ[1]) ⟶ nerve C,
          G.app _ (((Δ[1] : SSet.{u}).σ 0 (stdSimplex.obj₀Equiv.symm i), (k, b)) :
            ((Δ[1] : SSet.{u}) ⊗ (K ⊗ Δ[1])) _⦋1⦌) =
          (((const (stdSimplex.obj₀Equiv.symm i : (Δ[1] : SSet.{u}) _⦋0⦌) :
            (Δ[0] : SSet.{u}) ⟶ Δ[1]) ▷ (K ⊗ Δ[1])) ≫ G).app _ (t, (k, b)) := by
        intro G
        exact congrArg (G.app _) (Prod.ext (const_app_one (stdSimplex.obj₀Equiv.symm i) t).symm rfl)
      rw [key, key]
      fin_cases i
      · exact congrArg (fun G : (Δ[0] : SSet.{u}) ⊗ (K ⊗ Δ[1]) ⟶ nerve C => G.app _ (t, (k, b)))
          (coneSimplexLegs_face_zero E.edge E'.edge h)
      · exact congrArg (fun G : (Δ[0] : SSet.{u}) ⊗ (K ⊗ Δ[1]) ⟶ nerve C => G.app _ (t, (k, b)))
          (coneSimplexLegs_face_one E.edge E'.edge)
    · intro a k v
      obtain ⟨i, rfl⟩ : ∃ i : Fin 2, (SSet.stdSimplex.map (SimplexCategory.δ i)).app _
          (stdSimplex.obj₀Equiv.symm 0 : (Δ[0] : SSet.{u}) _⦋0⦌) = v := by
        obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
        refine ⟨1 - j, ?_⟩
        apply stdSimplex.obj₀Equiv.injective
        fin_cases j <;> rfl
      have key : ∀ G : (Δ[1] : SSet.{u}) ⊗ (K ⊗ Δ[1]) ⟶ nerve C,
          G.app _ ((a, (k, (Δ[1] : SSet.{u}).σ 0 ((SSet.stdSimplex.map (SimplexCategory.δ i)).app _
            (stdSimplex.obj₀Equiv.symm 0 : (Δ[0] : SSet.{u}) _⦋0⦌)))) :
              ((Δ[1] : SSet.{u}) ⊗ (K ⊗ Δ[1])) _⦋1⦌) =
          ((Δ[1] : SSet.{u}) ◁ (K ◁ SSet.stdSimplex.map (SimplexCategory.δ i)) ≫ G).app _
            (a, (k, (Δ[0] : SSet.{u}).σ 0 (stdSimplex.obj₀Equiv.symm 0))) := by
        intro G
        exact congrArg (G.app _)
          (Prod.ext rfl (Prod.ext rfl (NatTrans.naturality_apply _ _ _).symm))
      rw [key, key, hends]
  apply Edge.ext
  apply SSet.yonedaEquiv.symm.injective
  apply pullback.hom_ext
  · rw [← yonedaEquiv_symm_app_eq, ← yonedaEquiv_symm_app_eq]
    exact (expIhom K _).Φ.injective ((expSHom Δ[1] _).Φ.injective hG)
  · rw [← yonedaEquiv_symm_app_eq, ← yonedaEquiv_symm_app_eq, h]

/-- The legs of a cone at the diagram end `1` are the diagram. -/
theorem coneSimplexLegs_face_one_eq (e : (coneSpace p) _⦋0⦌) :
    ((const (stdSimplex.obj₀Equiv.symm 1 : (Δ[1] : SSet.{u}) _⦋0⦌) :
      (Δ[0] : SSet.{u}) ⟶ Δ[1]) ▷ (K ⊗ Δ[0])) ≫ coneSimplexLegs e = snd _ _ ≫ fst _ _ ≫ p := by
  rw [coneSimplexLegs_face]
  have h := congrArg (· ≫ snd _ _) (coneSimplexLegs_cond e)
  simp only [Category.assoc, lift_snd, comp_const] at h
  rw [h, show (const (diagramVertex (p ≫ (nerve C).toEHomStdSimplexZero)) :
        (Δ[0] : SSet.{u}) ⟶ _) =
        SSet.yonedaEquiv.symm (diagramVertex (p ≫ (nerve C).toEHomStdSimplexZero)) from
        SSet.yonedaEquiv.injective (by rw [SSet.yonedaEquiv_const, Equiv.apply_symm_apply]),
    diagramVertex, Equiv.symm_apply_apply]
  show (expSHom _ _).Φ (uncurry (curry _)) = _
  rw [uncurry_curry, ← Category.assoc, (expSHom _ _).nat, expSHom_toEHom, whiskerLeft_snd]

/-- The legs of a cone at the apex end `0` are constant at the apex. -/
theorem coneSimplexLegs_face_zero_eq (e : (coneSpace p) _⦋0⦌) :
    ((const (stdSimplex.obj₀Equiv.symm 0 : (Δ[1] : SSet.{u}) _⦋0⦌) :
      (Δ[0] : SSet.{u}) ⟶ Δ[1]) ▷ (K ⊗ Δ[0])) ≫ coneSimplexLegs e =
      snd _ _ ≫ snd _ _ ≫ SSet.yonedaEquiv.symm (coneApex e) := by
  rw [coneSimplexLegs_face]
  have h := congrArg (· ≫ fst _ _) (coneSimplexLegs_cond e)
  simp only [Category.assoc, lift_fst] at h
  rw [h]
  show (expSHom _ _).Φ (uncurry (_ ≫ curry _)) = _
  rw [uncurry_natural_left, uncurry_curry, ← Category.assoc, whiskerLeft_snd,
    (expSHom _ _).nat, expSHom_toEHom, whiskerLeft_snd]
  rfl

end NerveFiberLegs
