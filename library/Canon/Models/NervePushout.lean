import Canon.Models.NervePushoutLegs
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Colimits

universe u

noncomputable section

namespace NervePushout

open CategoryTheory Limits Simplicial SSet MonoidalCategory
  CartesianMonoidalCategory MonoidalClosed Opposite SimplicialCategory

variable {C : Type u} [SmallCategory C]

/-- A `2`-simplex of a nerve is determined by its faces `d₂` and `d₀`. -/
theorem nerve_eq_of_δ {σ τ : (nerve C) _⦋2⦌} (h₂ : (nerve C).δ 2 σ = (nerve C).δ 2 τ)
    (h₀ : (nerve C).δ 0 σ = (nerve C).δ 0 τ) : σ = τ := by
  obtain ⟨_, _, _, f, g, rfl⟩ := ComposableArrows.mk₂_surjective σ
  obtain ⟨_, _, _, f', g', rfl⟩ := ComposableArrows.mk₂_surjective τ
  rw [nerve.δ₂_mk₂_eq, nerve.δ₂_mk₂_eq] at h₂
  rw [nerve.δ₀_mk₂_eq, nerve.δ₀_mk₂_eq] at h₀
  exact ComposableArrows.ext₂_of_arrow
    (congrArg (fun F : ComposableArrows C 1 => Arrow.mk (F.map' 0 1)) h₂)
    (congrArg (fun F : ComposableArrows C 1 => Arrow.mk (F.map' 0 1)) h₀)

/-- Restricting along a section of `g` undoes the map of `g`. -/
theorem map_map_id {X : SSet.{u}} {m n : ℕ} (f : ⦋n⦌ ⟶ ⦋m⦌) (g : ⦋m⦌ ⟶ ⦋n⦌)
    (hfg : f ≫ g = 𝟙 _) (x : X _⦋n⦌) : X.map f.op (X.map g.op x) = x := by
  rw [← Functor.map_comp_apply, ← op_comp, hfg, op_id, Functor.map_id_apply]

/-- Two composites of simplicial maps that agree act alike. -/
theorem map_map_swap {X : SSet.{u}} {l m m' n : ℕ} (f : ⦋l⦌ ⟶ ⦋m⦌) (g : ⦋m⦌ ⟶ ⦋n⦌)
    (f' : ⦋l⦌ ⟶ ⦋m'⦌) (g' : ⦋m'⦌ ⟶ ⦋n⦌) (h : f ≫ g = f' ≫ g') (x : X _⦋n⦌) :
    X.map f.op (X.map g.op x) = X.map f'.op (X.map g'.op x) := by
  rw [← Functor.map_comp_apply, ← op_comp, h, op_comp, Functor.map_comp_apply]

/-- Faces commute with maps of simplicial sets. -/
theorem δ_app {X Y : SSet.{u}} (G : X ⟶ Y) {n : ℕ} (i : Fin (n + 2)) (x : X _⦋n + 1⦌) :
    Y.δ i (G.app _ x) = G.app _ (X.δ i x) :=
  (NatTrans.naturality_apply G (SimplexCategory.δ i).op x).symm

/-- Two maps `Δ¹ × (K × Δ¹) ⟶ N C` agreeing on the faces `{v} × K × Δ¹` and `Δ¹ × K × {v}`
agree: an edge `(a, k, b)` is the composite of `(a, k, b₀)` and `(a₁, k₁, b)`. -/
theorem nerve_hom_ext_faces {K : SSet.{u}} (G G' : (Δ[1] : SSet.{u}) ⊗ (K ⊗ Δ[1]) ⟶ nerve C)
    (hc : ∀ (v : (Δ[1] : SSet.{u}) _⦋0⦌) (k : K _⦋1⦌) (b : (Δ[1] : SSet.{u}) _⦋1⦌),
      G.app _ (((Δ[1] : SSet.{u}).σ 0 v, (k, b)) : ((Δ[1] : SSet.{u}) ⊗ (K ⊗ Δ[1])) _⦋1⦌) =
        G'.app _ ((Δ[1] : SSet.{u}).σ 0 v, (k, b)))
    (he : ∀ (a : (Δ[1] : SSet.{u}) _⦋1⦌) (k : K _⦋1⦌) (v : (Δ[1] : SSet.{u}) _⦋0⦌),
      G.app _ ((a, (k, (Δ[1] : SSet.{u}).σ 0 v)) : ((Δ[1] : SSet.{u}) ⊗ (K ⊗ Δ[1])) _⦋1⦌) =
        G'.app _ (a, (k, (Δ[1] : SSet.{u}).σ 0 v))) :
    G = G' := by
  apply esep_nerve C
  rintro ⟨a, k, b⟩
  let T : ((Δ[1] : SSet.{u}) ⊗ (K ⊗ Δ[1])) _⦋2⦌ :=
    ((Δ[1] : SSet.{u}).σ 1 a, (K.σ 1 k, (Δ[1] : SSet.{u}).σ 0 b))
  have h11 : SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.σ (1 : Fin 2) = 𝟙 _ := by
    ext i; fin_cases i <;> rfl
  have h10 : SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.σ (0 : Fin 2) = 𝟙 _ := by
    ext i; fin_cases i <;> rfl
  have h21 : SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.σ (1 : Fin 2) = 𝟙 _ := by
    ext i; fin_cases i <;> rfl
  have h20 : SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.σ (0 : Fin 2) =
      SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.δ (1 : Fin 2) := by
    ext i; fin_cases i <;> rfl
  have h01 : SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.σ (1 : Fin 2) =
      SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.δ (0 : Fin 2) := by
    ext i; fin_cases i <;> rfl
  have h00 : SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.σ (0 : Fin 2) = 𝟙 _ := by
    ext i; fin_cases i <;> rfl
  have e1 : ((Δ[1] : SSet.{u}) ⊗ (K ⊗ Δ[1])).δ 1 T = (a, (k, b)) :=
    Prod.ext (map_map_id _ _ h11 a) (Prod.ext (map_map_id _ _ h11 k) (map_map_id _ _ h10 b))
  have e2 : ((Δ[1] : SSet.{u}) ⊗ (K ⊗ Δ[1])).δ 2 T =
      (a, (k, (Δ[1] : SSet.{u}).σ 0 ((Δ[1] : SSet.{u}).δ 1 b))) :=
    Prod.ext (map_map_id _ _ h21 a) (Prod.ext (map_map_id _ _ h21 k) (map_map_swap _ _ _ _ h20 b))
  have e0 : ((Δ[1] : SSet.{u}) ⊗ (K ⊗ Δ[1])).δ 0 T =
      ((Δ[1] : SSet.{u}).σ 0 ((Δ[1] : SSet.{u}).δ 0 a), (K.σ 0 (K.δ 0 k), b)) :=
    Prod.ext (map_map_swap _ _ _ _ h01 a)
      (Prod.ext (map_map_swap _ _ _ _ h01 k) (map_map_id _ _ h00 b))
  have hT : G.app _ T = G'.app _ T := nerve_eq_of_δ
    (by rw [δ_app, δ_app, e2]; exact he _ _ _) (by rw [δ_app, δ_app, e0]; exact hc _ _ _)
  have := (δ_app G 1 T).symm.trans ((congrArg ((nerve C).δ 1) hT).trans (δ_app G' 1 T))
  rwa [e1] at this

section CoconeSpace

variable {K : SSet.{u}} {p : K ⟶ nerve C}

/-- The Yoneda point of `g x` is the Yoneda point of `x` followed by `g`. -/
theorem yonedaEquiv_symm_app_eq {X Y : SSet.{u}} {n : ℕ} (g : X ⟶ Y) (x : X _⦋n⦌) :
    SSet.yonedaEquiv.symm (g.app _ x) = SSet.yonedaEquiv.symm x ≫ g :=
  SSet.yonedaEquiv.injective (by rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply])

/-- The value of a constant map `Δ[0] ⟶ X` on `1`-simplices is a degenerate `1`-simplex. -/
theorem const_app_one {X : SSet.{u}} (x : X _⦋0⦌) (t : (Δ[0] : SSet.{u}) _⦋1⦌) :
    (const (X := Δ[0]) x).app _ t = X.σ 0 x := by
  exact congrArg (fun f : ⦋1⦌ ⟶ ⦋0⦌ => X.map f.op x)
    (by ext i; exact congrArg Fin.val (Subsingleton.elim (α := Fin 1) _ _))

/-- The legs of an `n`-simplex of the cocone space, a map `Δ¹ × (K × Δⁿ) ⟶ N C` (the first `Δ¹`
the cocone direction). -/
def simplexLegs {n : ℕ} (e : (coconeSpace p) _⦋n⦌) :
    (Δ[1] : SSet.{u}) ⊗ (K ⊗ Δ[n]) ⟶ nerve C :=
  (expSHom Δ[1] (nerve C)).Φ ((expIhom K _).Φ
    (SSet.yonedaEquiv.symm ((pullback.fst _ _ : coconeSpace p ⟶ _).app _ e)))

/-- The legs of a face are the restricted legs. -/
theorem simplexLegs_map {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) (e : (coconeSpace p) _⦋n⦌) :
    simplexLegs ((coconeSpace p).map f.op e) =
      (Δ[1] : SSet.{u}) ◁ (K ◁ SSet.stdSimplex.map f) ≫ simplexLegs e := by
  rw [simplexLegs, simplexLegs, ← (expSHom Δ[1] _).nat, ← (expIhom K _).nat,
    SSet.yonedaEquiv_symm_naturality_left, NatTrans.naturality_apply]

/-- The pullback condition of a simplex of the cocone space. -/
theorem simplexLegs_cond {n : ℕ} (e : (coconeSpace p) _⦋n⦌) :
    SSet.yonedaEquiv.symm ((pullback.fst _ _ : coconeSpace p ⟶ _).app _ e) ≫
        lift ((ihom K).map ((nerve C).evVertex 0)) ((ihom K).map ((nerve C).evVertex 1)) =
      SSet.yonedaEquiv.symm ((pullback.snd _ _ : coconeSpace p ⟶ _).app _ e) ≫
        lift (const (diagramVertex (p ≫ (nerve C).toEHomStdSimplexZero)))
          (curry (snd K (nerve C) ≫ (nerve C).toEHomStdSimplexZero)) := by
  rw [yonedaEquiv_symm_app_eq, yonedaEquiv_symm_app_eq, Category.assoc, Category.assoc,
    pullback.condition]

/-- The faces `{v} × K × Δⁿ` of the legs are read off the pullback condition. -/
theorem simplexLegs_face {n : ℕ} (e : (coconeSpace p) _⦋n⦌) (v : Fin 2) :
    ((const (stdSimplex.obj₀Equiv.symm v : (Δ[1] : SSet.{u}) _⦋0⦌) :
      (Δ[0] : SSet.{u}) ⟶ Δ[1]) ▷ (K ⊗ Δ[n])) ≫ simplexLegs e =
      (expSHom Δ[0] (nerve C)).Φ ((expIhom K _).Φ
        (SSet.yonedaEquiv.symm ((pullback.fst _ _ : coconeSpace p ⟶ _).app _ e) ≫
          (ihom K).map ((nerve C).evVertex v))) := by
  rw [uncurry_comp_map, expSHom_evVertex]
  rfl

/-- Any two simplices of the cocone space have the same legs at the diagram end `0`. -/
theorem simplexLegs_face_zero {n : ℕ} (e e' : (coconeSpace p) _⦋n⦌) :
    ((const (stdSimplex.obj₀Equiv.symm 0 : (Δ[1] : SSet.{u}) _⦋0⦌) :
      (Δ[0] : SSet.{u}) ⟶ Δ[1]) ▷ (K ⊗ Δ[n])) ≫ simplexLegs e =
      ((const (stdSimplex.obj₀Equiv.symm 0 : (Δ[1] : SSet.{u}) _⦋0⦌) :
      (Δ[0] : SSet.{u}) ⟶ Δ[1]) ▷ (K ⊗ Δ[n])) ≫ simplexLegs e' := by
  rw [simplexLegs_face, simplexLegs_face]
  have h := congrArg (· ≫ fst _ _) (simplexLegs_cond e)
  have h' := congrArg (· ≫ fst _ _) (simplexLegs_cond e')
  simp only [Category.assoc, lift_fst, comp_const] at h h'
  rw [h, h']

/-- Two simplices of the cocone space with the same apex have the same legs at the apex end. -/
theorem simplexLegs_face_one {n : ℕ} (e e' : (coconeSpace p) _⦋n⦌)
    (h : (pullback.snd _ _ : coconeSpace p ⟶ _).app _ e =
      (pullback.snd _ _ : coconeSpace p ⟶ _).app _ e') :
    ((const (stdSimplex.obj₀Equiv.symm 1 : (Δ[1] : SSet.{u}) _⦋0⦌) :
      (Δ[0] : SSet.{u}) ⟶ Δ[1]) ▷ (K ⊗ Δ[n])) ≫ simplexLegs e =
      ((const (stdSimplex.obj₀Equiv.symm 1 : (Δ[1] : SSet.{u}) _⦋0⦌) :
      (Δ[0] : SSet.{u}) ⟶ Δ[1]) ▷ (K ⊗ Δ[n])) ≫ simplexLegs e' := by
  rw [simplexLegs_face, simplexLegs_face]
  have h₁ := congrArg (· ≫ snd _ _) (simplexLegs_cond e)
  have h₁' := congrArg (· ≫ snd _ _) (simplexLegs_cond e')
  simp only [Category.assoc, lift_snd] at h₁ h₁'
  rw [h₁, h₁', h]

/-- Two edges `c ⟶ d` of the cocone space `coconeSpace p` with the same apex edge (their images
under the second pullback projection agree) are equal. -/
theorem coconeSpace_edge_ext {c d : (coconeSpace p) _⦋0⦌} (E E' : (coconeSpace p).Edge c d)
    (h : (pullback.snd _ _ : coconeSpace p ⟶ _).app _ E.edge =
      (pullback.snd _ _ : coconeSpace p ⟶ _).app _ E'.edge) : E = E' := by
  have hends (i : Fin 2) :
      (Δ[1] : SSet.{u}) ◁ (K ◁ SSet.stdSimplex.map (SimplexCategory.δ i)) ≫ simplexLegs E.edge =
        (Δ[1] : SSet.{u}) ◁ (K ◁ SSet.stdSimplex.map (SimplexCategory.δ i)) ≫
          simplexLegs E'.edge := by
    rw [← simplexLegs_map, ← simplexLegs_map]
    fin_cases i
    · exact congrArg simplexLegs (E.tgt_eq.trans E'.tgt_eq.symm)
    · exact congrArg simplexLegs (E.src_eq.trans E'.src_eq.symm)
  have hG : simplexLegs E.edge = simplexLegs E'.edge := by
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
          (simplexLegs_face_zero E.edge E'.edge)
      · exact congrArg (fun G : (Δ[0] : SSet.{u}) ⊗ (K ⊗ Δ[1]) ⟶ nerve C => G.app _ (t, (k, b)))
          (simplexLegs_face_one E.edge E'.edge h)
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

/-- The legs of a cocone at the diagram end `0` are the diagram. -/
theorem simplexLegs_face_zero_eq (e : (coconeSpace p) _⦋0⦌) :
    ((const (stdSimplex.obj₀Equiv.symm 0 : (Δ[1] : SSet.{u}) _⦋0⦌) :
      (Δ[0] : SSet.{u}) ⟶ Δ[1]) ▷ (K ⊗ Δ[0])) ≫ simplexLegs e = snd _ _ ≫ fst _ _ ≫ p := by
  rw [simplexLegs_face]
  have h := congrArg (· ≫ fst _ _) (simplexLegs_cond e)
  simp only [Category.assoc, lift_fst, comp_const] at h
  rw [h, show (const (diagramVertex (p ≫ (nerve C).toEHomStdSimplexZero)) :
        (Δ[0] : SSet.{u}) ⟶ _) =
        SSet.yonedaEquiv.symm (diagramVertex (p ≫ (nerve C).toEHomStdSimplexZero)) from
        SSet.yonedaEquiv.injective (by rw [SSet.yonedaEquiv_const, Equiv.apply_symm_apply]),
    diagramVertex, Equiv.symm_apply_apply]
  show (expSHom _ _).Φ (uncurry (curry _)) = _
  rw [uncurry_curry, ← Category.assoc, (expSHom _ _).nat, expSHom_toEHom, whiskerLeft_snd]

/-- The legs of a cocone at the apex end `1` are constant at the apex. -/
theorem simplexLegs_face_one_eq (e : (coconeSpace p) _⦋0⦌) :
    ((const (stdSimplex.obj₀Equiv.symm 1 : (Δ[1] : SSet.{u}) _⦋0⦌) :
      (Δ[0] : SSet.{u}) ⟶ Δ[1]) ▷ (K ⊗ Δ[0])) ≫ simplexLegs e =
      snd _ _ ≫ snd _ _ ≫ SSet.yonedaEquiv.symm (coconeApex e) := by
  rw [simplexLegs_face]
  have h := congrArg (· ≫ snd _ _) (simplexLegs_cond e)
  simp only [Category.assoc, lift_snd] at h
  rw [h]
  show (expSHom _ _).Φ (uncurry (_ ≫ curry _)) = _
  rw [uncurry_natural_left, uncurry_curry, ← Category.assoc, whiskerLeft_snd,
    (expSHom _ _).nat, expSHom_toEHom, whiskerLeft_snd]
  rfl

end CoconeSpace

section CoconeLegs

variable {K : SSet.{u}} {p : K ⟶ nerve C}

/-- The vertex `0` of `Δ¹`. -/
abbrev v₀ : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0

/-- The vertex `1` of `Δ¹`. -/
abbrev v₁ : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 1

/-- The `1`-simplex of `Δ⁰`. -/
abbrev t₁ : (Δ[0] : SSet.{u}) _⦋1⦌ := stdSimplex.const 0 0 _

/-- The `2`-simplex of `Δ⁰`. -/
abbrev t₂ : (Δ[0] : SSet.{u}) _⦋2⦌ := stdSimplex.const 0 0 _

/-- `Δ⁰` has one simplex in each degree. -/
theorem pt_eq {n : ℕ} (a b : (Δ[0] : SSet.{u}) _⦋n⦌) : a = b :=
  SSet.stdSimplex.ext _ _ fun _ => Subsingleton.elim (α := Fin 1) _ _

/-- The source of the identity edge of `Δ¹` is `0`. -/
theorem δ_one_ι₁ : (Δ[1] : SSet.{u}).δ 1 ι₁ = v₀ :=
  SSet.stdSimplex.ext _ _ fun i => by fin_cases i; rfl

/-- The target of the identity edge of `Δ¹` is `1`. -/
theorem δ_zero_ι₁ : (Δ[1] : SSet.{u}).δ 0 ι₁ = v₁ :=
  SSet.stdSimplex.ext _ _ fun i => by fin_cases i; rfl

open SimplexCategory in
/-- A simplicial identity. -/
theorem sδσ₂₀ : δ (2 : Fin 3) ≫ σ (0 : Fin 2) = σ (0 : Fin 1) ≫ δ (1 : Fin 2) := by
  ext i; fin_cases i <;> rfl

open SimplexCategory in
/-- A simplicial identity. -/
theorem sδσ₂₁ : δ (2 : Fin 3) ≫ σ (1 : Fin 2) = 𝟙 _ := by
  ext i; fin_cases i <;> rfl

open SimplexCategory in
/-- A simplicial identity. -/
theorem sδσ₀₀ : δ (0 : Fin 3) ≫ σ (0 : Fin 2) = 𝟙 _ := by
  ext i; fin_cases i <;> rfl

open SimplexCategory in
/-- A simplicial identity. -/
theorem sδσ₀₁ : δ (0 : Fin 3) ≫ σ (1 : Fin 2) = σ (0 : Fin 1) ≫ δ (0 : Fin 2) := by
  ext i; fin_cases i <;> rfl

open SimplexCategory in
/-- A simplicial identity. -/
theorem sδσ₁₀ : δ (1 : Fin 3) ≫ σ (0 : Fin 2) = 𝟙 _ := by
  ext i; fin_cases i <;> rfl

open SimplexCategory in
/-- A simplicial identity. -/
theorem sδσ₁₁ : δ (1 : Fin 3) ≫ σ (1 : Fin 2) = 𝟙 _ := by
  ext i; fin_cases i <;> rfl

/-- Two composites of faces that agree act alike. -/
theorem δδ_swap {X : SSet.{u}} (i : Fin 2) (j : Fin 3) (i' : Fin 2) (j' : Fin 3)
    (h : SimplexCategory.δ i ≫ SimplexCategory.δ j = SimplexCategory.δ i' ≫ SimplexCategory.δ j')
    (s : X _⦋2⦌) : X.δ i (X.δ j s) = X.δ i' (X.δ j' s) :=
  map_map_swap _ _ _ _ h s

/-- Both faces of a degenerate edge are its vertex. -/
theorem δ_σ_zero {X : SSet.{u}} (i : Fin 2) (x : X _⦋0⦌) : X.δ i (X.σ 0 x) = x :=
  map_map_id _ _ (by ext j; fin_cases i <;> fin_cases j <;> rfl) x

/-- At the diagram end the legs are the diagram. -/
theorem simplexLegs_app_zero (d : (coconeSpace p) _⦋0⦌) (k : K _⦋1⦌) :
    (simplexLegs d).app _ (((Δ[1] : SSet.{u}).σ 0 v₀, (k, t₁)) :
      ((Δ[1] : SSet.{u}) ⊗ (K ⊗ Δ[0])) _⦋1⦌) = p.app _ k := by
  rw [← const_app_one v₀ t₁]
  exact congrArg (fun G => G.app _ ((t₁, (k, t₁)) : ((Δ[0] : SSet.{u}) ⊗ (K ⊗ Δ[0])) _⦋1⦌))
    (simplexLegs_face_zero_eq d)

/-- At the apex end the legs are the identity of the apex. -/
theorem simplexLegs_app_one (d : (coconeSpace p) _⦋0⦌) (k : K _⦋1⦌) :
    (simplexLegs d).app _ (((Δ[1] : SSet.{u}).σ 0 v₁, (k, t₁)) :
      ((Δ[1] : SSet.{u}) ⊗ (K ⊗ Δ[0])) _⦋1⦌) = (nerve C).σ 0 (coconeApex d) := by
  rw [← const_app_one v₁ t₁]
  refine (congrArg (fun G => G.app _ ((t₁, (k, t₁)) : ((Δ[0] : SSet.{u}) ⊗ (K ⊗ Δ[0])) _⦋1⦌))
    (simplexLegs_face_one_eq d)).trans ?_
  have ht : stdSimplex.objEquiv t₁.{u} = SimplexCategory.σ 0 := by
    ext j
    exact congrArg Fin.val (Subsingleton.elim (α := Fin 1) _ _)
  show (nerve C).map (stdSimplex.objEquiv t₁.{u}).op _ = _
  rw [ht]
  rfl

/-- The triangle `(0, k₀) → (0, k₁) → (1, k₁)` of the legs over an edge `k`. -/
def triOne (k : K _⦋1⦌) : ((Δ[1] : SSet.{u}) ⊗ (K ⊗ Δ[0])) _⦋2⦌ :=
  ((Δ[1] : SSet.{u}).σ 0 ι₁, (K.σ 1 k, t₂))

/-- The triangle `(0, k₀) → (1, k₀) → (1, k₁)` of the legs over an edge `k`. -/
def triTwo (k : K _⦋1⦌) : ((Δ[1] : SSet.{u}) ⊗ (K ⊗ Δ[0])) _⦋2⦌ :=
  ((Δ[1] : SSet.{u}).σ 1 ι₁, (K.σ 0 k, t₂))

/-- The face `d₂` of `triOne k`. -/
theorem triOne_δ₂ (k : K _⦋1⦌) : ((Δ[1] : SSet.{u}) ⊗ (K ⊗ Δ[0])).δ 2 (triOne k) =
    ((Δ[1] : SSet.{u}).σ 0 v₀, (k, t₁)) :=
  Prod.ext ((map_map_swap _ _ _ _ sδσ₂₀ _).trans (congrArg _ δ_one_ι₁))
    (Prod.ext (map_map_id _ _ sδσ₂₁ k) (pt_eq _ _))

/-- The face `d₀` of `triOne k`. -/
theorem triOne_δ₀ (k : K _⦋1⦌) : ((Δ[1] : SSet.{u}) ⊗ (K ⊗ Δ[0])).δ 0 (triOne k) =
    (ι₁, (K.σ 0 (K.δ 0 k), t₁)) :=
  Prod.ext (map_map_id (X := (Δ[1] : SSet.{u})) _ _ sδσ₀₀ ι₁)
    (Prod.ext (map_map_swap _ _ _ _ sδσ₀₁ k) (pt_eq _ _))

/-- The face `d₁` of `triOne k`. -/
theorem triOne_δ₁ (k : K _⦋1⦌) : ((Δ[1] : SSet.{u}) ⊗ (K ⊗ Δ[0])).δ 1 (triOne k) =
    (ι₁, (k, t₁)) :=
  Prod.ext (map_map_id (X := (Δ[1] : SSet.{u})) _ _ sδσ₁₀ ι₁)
    (Prod.ext (map_map_id _ _ sδσ₁₁ k) (pt_eq _ _))

/-- The face `d₂` of `triTwo k`. -/
theorem triTwo_δ₂ (k : K _⦋1⦌) : ((Δ[1] : SSet.{u}) ⊗ (K ⊗ Δ[0])).δ 2 (triTwo k) =
    (ι₁, (K.σ 0 (K.δ 1 k), t₁)) :=
  Prod.ext (map_map_id (X := (Δ[1] : SSet.{u})) _ _ sδσ₂₁ ι₁)
    (Prod.ext (map_map_swap _ _ _ _ sδσ₂₀ k) (pt_eq _ _))

/-- The face `d₀` of `triTwo k`. -/
theorem triTwo_δ₀ (k : K _⦋1⦌) : ((Δ[1] : SSet.{u}) ⊗ (K ⊗ Δ[0])).δ 0 (triTwo k) =
    ((Δ[1] : SSet.{u}).σ 0 v₁, (k, t₁)) :=
  Prod.ext ((map_map_swap _ _ _ _ sδσ₀₁ _).trans (congrArg _ δ_zero_ι₁))
    (Prod.ext (map_map_id _ _ sδσ₀₀ k) (pt_eq _ _))

/-- The face `d₁` of `triTwo k`. -/
theorem triTwo_δ₁ (k : K _⦋1⦌) : ((Δ[1] : SSet.{u}) ⊗ (K ⊗ Δ[0])).δ 1 (triTwo k) =
    (ι₁, (k, t₁)) :=
  Prod.ext (map_map_id (X := (Δ[1] : SSet.{u})) _ _ sδσ₁₁ ι₁)
    (Prod.ext (map_map_id _ _ sδσ₁₀ k) (pt_eq _ _))

/-- The image of `triOne k` under the legs. -/
abbrev legTriOne (d : (coconeSpace p) _⦋0⦌) (k : K _⦋1⦌) : (nerve C) _⦋2⦌ :=
  (simplexLegs d).app _ (triOne k)

/-- The image of `triTwo k` under the legs. -/
abbrev legTriTwo (d : (coconeSpace p) _⦋0⦌) (k : K _⦋1⦌) : (nerve C) _⦋2⦌ :=
  (simplexLegs d).app _ (triTwo k)

/-- The face `d₂` of `legTriOne d k` is the diagram edge. -/
theorem legTriOne_δ₂ (d : (coconeSpace p) _⦋0⦌) (k : K _⦋1⦌) :
    (nerve C).δ 2 (legTriOne d k) = p.app _ k :=
  (δ_app _ 2 _).trans ((congrArg ((simplexLegs d).app _) (triOne_δ₂ k)).trans
    (simplexLegs_app_zero d k))

/-- The two triangles share their face `d₁`. -/
theorem legTriOne_δ₁ (d : (coconeSpace p) _⦋0⦌) (k : K _⦋1⦌) :
    (nerve C).δ 1 (legTriOne d k) = (nerve C).δ 1 (legTriTwo d k) := by
  rw [δ_app, δ_app, triOne_δ₁, triTwo_δ₁]

/-- The face `d₀` of `legTriTwo d k` is the identity of the apex. -/
theorem legTriTwo_δ₀ (d : (coconeSpace p) _⦋0⦌) (k : K _⦋1⦌) :
    (nerve C).δ 0 (legTriTwo d k) = (nerve C).σ 0 (coconeApex d) :=
  (δ_app _ 0 _).trans ((congrArg ((simplexLegs d).app _) (triTwo_δ₀ k)).trans
    (simplexLegs_app_one d k))

/-- The face `d₂` of `legTriTwo d k` is the leg at the source of `k`. -/
theorem legTriTwo_δ₂ (d : (coconeSpace p) _⦋0⦌) (k : K _⦋1⦌) :
    (nerve C).δ 2 (legTriTwo d k) =
      (simplexLegs d).app _ ((ι₁, (K.σ 0 (K.δ 1 k), t₁)) :
        ((Δ[1] : SSet.{u}) ⊗ (K ⊗ Δ[0])) _⦋1⦌) :=
  (δ_app _ 2 _).trans (congrArg _ (triTwo_δ₂ k))

/-- The last vertex of `legTriOne d k` is the apex. -/
theorem legTri_apex (d : (coconeSpace p) _⦋0⦌) (k : K _⦋1⦌) :
    (nerve C).δ 0 ((nerve C).δ 1 (legTriOne d k)) = coconeApex d := by
  rw [legTriOne_δ₁, δδ_swap 0 1 0 0 (by ext i; fin_cases i; rfl),
    legTriTwo_δ₀, δ_σ_zero]

variable {a b : C} {g : a ⟶ b}

/-- The first vertex of `legTriOne d k` is the source of `k`. -/
theorem legTri_base (d : (coconeSpace p) _⦋0⦌) {k : K _⦋1⦌} (hk : p.app _ k = (edgeOf g).edge) :
    (nerve C).δ 1 ((nerve C).δ 1 (legTriOne d k)) = nerveEquiv.symm a := by
  rw [δδ_swap 1 1 1 2 (by ext i; fin_cases i; rfl),
    legTriOne_δ₂, hk]
  exact (edgeOf g).src_eq

/-- The leg `b ⟶ apex` of a cocone over an edge `k` of the diagram with image `g : a ⟶ b`. -/
def legEdge (d : (coconeSpace p) _⦋0⦌) {k : K _⦋1⦌} (hk : p.app _ k = (edgeOf g).edge) :
    (nerve C).Edge (nerveEquiv.symm b) (coconeApex d) :=
  Edge.mk ((nerve C).δ 0 (legTriOne d k))
    (by
      rw [δδ_swap 1 0 0 2
        (by ext i; fin_cases i; rfl), legTriOne_δ₂, hk]
      exact (edgeOf g).tgt_eq)
    (by
      rw [δδ_swap 0 0 0 1
        (by ext i; fin_cases i; rfl)]
      exact legTri_apex d k)

/-- The diagonal `a ⟶ apex` over `k`. -/
def diagEdge (d : (coconeSpace p) _⦋0⦌) {k : K _⦋1⦌} (hk : p.app _ k = (edgeOf g).edge) :
    (nerve C).Edge (nerveEquiv.symm a) (coconeApex d) :=
  Edge.mk ((nerve C).δ 1 (legTriOne d k)) (legTri_base d hk) (legTri_apex d k)

/-- The leg `a ⟶ apex` at the source of `k`. -/
def baseEdge (d : (coconeSpace p) _⦋0⦌) {k : K _⦋1⦌} (hk : p.app _ k = (edgeOf g).edge) :
    (nerve C).Edge (nerveEquiv.symm a) (coconeApex d) :=
  Edge.mk ((nerve C).δ 2 (legTriTwo d k))
    (by
      rw [δδ_swap 1 2 1 1
        (by ext i; fin_cases i; rfl), ← legTriOne_δ₁]
      exact legTri_base d hk)
    (by
      rw [δδ_swap 0 2 1 0
        (by ext i; fin_cases i; rfl), legTriTwo_δ₀, δ_σ_zero])

/-- The leg over `k` composed with `g` is the leg at the source of `k`. -/
theorem legEdge_comm (d : (coconeSpace p) _⦋0⦌) {k : K _⦋1⦌} (hk : p.app _ k = (edgeOf g).edge) :
    g ≫ nerve.homEquiv (legEdge d hk) = nerve.homEquiv (baseEdge d hk) := by
  have h₁ := nerve.homEquiv_comp (Edge.CompStruct.mk (legTriOne d k)
    (e₀₁ := edgeOf g) (e₁₂ := legEdge d hk) (e₀₂ := diagEdge d hk)
    (by rw [legTriOne_δ₂, hk]) rfl rfl)
  have h₂ := nerve.homEquiv_comp (Edge.CompStruct.mk (legTriTwo d k)
    (e₀₁ := baseEdge d hk) (e₁₂ := Edge.id (coconeApex d)) (e₀₂ := diagEdge d hk)
    rfl (legTriTwo_δ₀ d k) (legTriOne_δ₁ d k).symm)
  rw [nerve.homEquiv_edgeMk] at h₁
  refine h₁.trans (h₂.symm.trans ?_)
  exact (congrArg (nerve.homEquiv (baseEdge d hk) ≫ ·) (nerve.homEquiv_id _)).trans
    (Category.comp_id _)

end CoconeLegs

section CoconeOfVertex

variable {x'' x y'' : C} {gpp : x'' ⟶ x} {fpp : x'' ⟶ y''}

/-- The span on the edge `0 ⟶ 1` of `Λ[2, 0]` is `g''`. -/
theorem hornSpan_app_ι₀₁ :
    (hornSpan.{u} (edgeOf gpp) (edgeOf fpp)).app _ (SSet.yonedaEquiv horn₂₀.ι₀₁) =
      (edgeOf gpp).edge := by
  show SSet.yonedaEquiv (horn₂₀.ι₀₁ ≫ hornSpan.{u} (edgeOf gpp) (edgeOf fpp)) = _
  rw [show horn₂₀.ι₀₁ ≫ hornSpan.{u} (edgeOf gpp) (edgeOf fpp) =
      SSet.yonedaEquiv.symm (edgeOf gpp).edge from horn₂₀.isPushout.inl_desc _ _ _,
    Equiv.apply_symm_apply]

/-- The span on the edge `0 ⟶ 2` of `Λ[2, 0]` is `f''`. -/
theorem hornSpan_app_ι₀₂ :
    (hornSpan.{u} (edgeOf gpp) (edgeOf fpp)).app _ (SSet.yonedaEquiv horn₂₀.ι₀₂) =
      (edgeOf fpp).edge := by
  show SSet.yonedaEquiv (horn₂₀.ι₀₂ ≫ hornSpan.{u} (edgeOf gpp) (edgeOf fpp)) = _
  rw [show horn₂₀.ι₀₂ ≫ hornSpan.{u} (edgeOf gpp) (edgeOf fpp) =
      SSet.yonedaEquiv.symm (edgeOf fpp).edge from horn₂₀.isPushout.inr_desc _ _ _,
    Equiv.apply_symm_apply]

/-- The two edges of `Λ[2, 0]` share their source. -/
theorem horn_δ_one_ι₀₁_ι₀₂ : (Λ[2, 0] : SSet.{u}).δ 1 (SSet.yonedaEquiv horn₂₀.ι₀₁) =
    (Λ[2, 0] : SSet.{u}).δ 1 (SSet.yonedaEquiv horn₂₀.ι₀₂) :=
  Subtype.ext (SSet.stdSimplex.ext _ _ fun i => by fin_cases i; rfl)

/-- The pushout cocone of `C` carried by a vertex `d` of the cocone space of the span
`hornSpan g'' f''` in `nerve C`: apex the apex of `d`, legs read off the legs of `d`. -/
def coconeOfVertex (d : (coconeSpace (hornSpan.{u} (edgeOf gpp) (edgeOf fpp))) _⦋0⦌) :
    PushoutCocone gpp fpp :=
  PushoutCocone.mk (W := nerveEquiv (coconeApex d))
    (nerve.homEquiv (legEdge d hornSpan_app_ι₀₁)) (nerve.homEquiv (legEdge d hornSpan_app_ι₀₂))
    (by
      rw [legEdge_comm, legEdge_comm]
      refine congrArg nerve.homEquiv (Edge.ext ?_)
      change (nerve C).δ 2 (legTriTwo d _) = (nerve C).δ 2 (legTriTwo d _)
      rw [legTriTwo_δ₂, legTriTwo_δ₂, horn_δ_one_ι₀₁_ι₀₂])

end CoconeOfVertex

section PushoutNerve

variable {x'' x y'' : C} {gpp : x'' ⟶ x} {fpp : x'' ⟶ y''}

/-- Equal edges of a nerve come from equal morphisms. -/
theorem mk₁_inj {a b : C} {f g : a ⟶ b}
    (h : (ComposableArrows.mk₁ f : ComposableArrows C 1) = ComposableArrows.mk₁ g) : f = g := by
  have h' : edgeOf f = edgeOf g := Edge.ext h
  rw [← nerve.homEquiv_edgeMk f, ← nerve.homEquiv_edgeMk g]
  exact congrArg _ h'

/-- The long edge of a triangle of a nerve is the composite. -/
theorem nerve_δ₁_eq {σ : (nerve C) _⦋2⦌} {a b c : C} {f : a ⟶ b} {g : b ⟶ c}
    (h₂ : (nerve C).δ 2 σ = ComposableArrows.mk₁ f)
    (h₀ : (nerve C).δ 0 σ = ComposableArrows.mk₁ g) :
    (nerve C).δ 1 σ = ComposableArrows.mk₁ (f ≫ g) := by
  have e : σ = ComposableArrows.mk₂ f g :=
    nerve_eq_of_δ (h₂.trans (nerve.δ₂_mk₂_eq f g).symm) (h₀.trans (nerve.δ₀_mk₂_eq f g).symm)
  rw [e]
  exact nerve.δ₁_mk₂_eq f g

/-- An edge of a nerve is the edge of its morphism. -/
theorem edge_mk₁ {a b : ComposableArrows C 0} (e : (nerve C).Edge a b) :
    e.edge = ComposableArrows.mk₁ (nerve.homEquiv e) :=
  ((nerve.mk₁_homEquiv_apply e).trans (ComposableArrows.mk₁_hom _)).symm

/-- The legs of `coconeVertex s` are `legsMap` of its functor. -/
theorem simplexLegs_coconeVertex (s : PushoutCocone gpp fpp) :
    simplexLegs (coconeVertex s) = legsMap (coconeFunctor s) := by
  rw [simplexLegs, coconeVertex, ← SSet.yonedaEquiv_comp, pullback.lift_fst,
    Equiv.symm_apply_apply]
  exact expSHom_coconeLegs s

/-- The apex of `coconeVertex s` is the apex of `s`. -/
theorem coconeApex_coconeVertex (s : PushoutCocone gpp fpp) :
    coconeApex (coconeVertex s) = nerveEquiv.symm s.pt := by
  rw [coconeApex, coconeVertex, ← SSet.yonedaEquiv_comp, pullback.lift_snd]
  exact SSet.yonedaEquiv.apply_symm_apply _

/-- The vertex `0` of `Λ[2, 0]`. -/
abbrev hv₀ : (Λ[2, 0] : SSet.{u}) _⦋0⦌ := (Λ[2, 0] : SSet.{u}).δ 1 (SSet.yonedaEquiv horn₂₀.ι₀₁)

/-- The vertex `1` of `Λ[2, 0]`. -/
abbrev hv₁ : (Λ[2, 0] : SSet.{u}) _⦋0⦌ := (Λ[2, 0] : SSet.{u}).δ 0 (SSet.yonedaEquiv horn₂₀.ι₀₁)

/-- The vertex `2` of `Λ[2, 0]`. -/
abbrev hv₂ : (Λ[2, 0] : SSet.{u}) _⦋0⦌ := (Λ[2, 0] : SSet.{u}).δ 0 (SSet.yonedaEquiv horn₂₀.ι₀₂)

/-- `Λ[2, 0]` has the three vertices `0, 1, 2`. -/
theorem horn_vertex (v : (Λ[2, 0] : SSet.{u}) _⦋0⦌) : v = hv₀ ∨ v = hv₁ ∨ v = hv₂ := by
  obtain ⟨w, hw⟩ := v
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective w
  fin_cases i
  · exact Or.inl (Subtype.ext (SSet.stdSimplex.ext _ _ fun j => by fin_cases j; rfl))
  · exact Or.inr (Or.inl (Subtype.ext (SSet.stdSimplex.ext _ _ fun j => by fin_cases j; rfl)))
  · exact Or.inr (Or.inr (Subtype.ext (SSet.stdSimplex.ext _ _ fun j => by fin_cases j; rfl)))

/-- The cocone functor from the span to the apex is the leg. -/
theorem coconeFunctor_leg (s : PushoutCocone gpp fpp) (j : WalkingSpan)
    (φ : ((0 : Fin 2), j) ⟶ ((1 : Fin 2), j)) : (coconeFunctor s).map φ = s.ι.app j := by
  obtain ⟨φ₁, φ₂⟩ := φ
  obtain rfl : φ₂ = 𝟙 _ := Subsingleton.elim _ _
  exact Category.comp_id _

/-- The cocone functor is the identity of the apex at the apex. -/
theorem coconeFunctor_apex (s : PushoutCocone gpp fpp) (j j' : WalkingSpan)
    (φ : ((1 : Fin 2), j) ⟶ ((1 : Fin 2), j')) : (coconeFunctor s).map φ = 𝟙 s.pt := by
  obtain ⟨φ₁, φ₂⟩ := φ
  obtain rfl : φ₁ = 𝟙 _ := Subsingleton.elim _ _
  exact (Category.id_comp _).trans rfl

/-- The cocone functor on the first arm of the span is `g''`. -/
theorem coconeFunctor_fst (s : PushoutCocone gpp fpp)
    (φ : ((0 : Fin 2), WalkingSpan.zero) ⟶ ((0 : Fin 2), WalkingSpan.left)) :
    (coconeFunctor s).map φ = gpp := by
  obtain ⟨φ₁, φ₂⟩ := φ
  obtain rfl : φ₁ = 𝟙 _ := Subsingleton.elim _ _
  obtain rfl : φ₂ = WalkingSpan.Hom.fst := Subsingleton.elim _ _
  exact (Category.id_comp _).trans rfl

/-- The cocone functor on the second arm of the span is `f''`. -/
theorem coconeFunctor_snd (s : PushoutCocone gpp fpp)
    (φ : ((0 : Fin 2), WalkingSpan.zero) ⟶ ((0 : Fin 2), WalkingSpan.right)) :
    (coconeFunctor s).map φ = fpp := by
  obtain ⟨φ₁, φ₂⟩ := φ
  obtain rfl : φ₁ = 𝟙 _ := Subsingleton.elim _ _
  obtain rfl : φ₂ = WalkingSpan.Hom.snd := Subsingleton.elim _ _
  exact (Category.id_comp _).trans rfl

/-- The leg of `coconeVertex s` at a vertex of the horn is the leg of `s`. -/
theorem coconeVertex_leg (s : PushoutCocone gpp fpp) (v : (Λ[2, 0] : SSet.{u}) _⦋0⦌) :
    (simplexLegs (coconeVertex s)).app _
      ((ι₁, ((Λ[2, 0] : SSet.{u}).σ 0 v, t₁)) : LegShape.{u} _⦋1⦌) =
      ComposableArrows.mk₁ (s.ι.app (spanObj (stdSimplex.obj₀Equiv v.1))) := by
  rw [simplexLegs_coconeVertex]
  exact (legsMap_app_one _ _).trans (congrArg ComposableArrows.mk₁ (coconeFunctor_leg s _ _))

/-- Maps `Δ¹ × (K × Δ⁰) ⟶ N C` agreeing on `{v} × K` and on the legs `Δ¹ × {x}` agree. -/
theorem nerve_hom_ext_faces₀ {K : SSet.{u}} (G G' : (Δ[1] : SSet.{u}) ⊗ (K ⊗ Δ[0]) ⟶ nerve C)
    (hc : ∀ (v : (Δ[1] : SSet.{u}) _⦋0⦌) (k : K _⦋1⦌),
      G.app _ (((Δ[1] : SSet.{u}).σ 0 v, (k, t₁)) : ((Δ[1] : SSet.{u}) ⊗ (K ⊗ Δ[0])) _⦋1⦌) =
        G'.app _ ((Δ[1] : SSet.{u}).σ 0 v, (k, t₁)))
    (he : ∀ x : K _⦋0⦌,
      G.app _ ((ι₁, (K.σ 0 x, t₁)) : ((Δ[1] : SSet.{u}) ⊗ (K ⊗ Δ[0])) _⦋1⦌) =
        G'.app _ (ι₁, (K.σ 0 x, t₁))) :
    G = G' := by
  apply esep_nerve C
  rintro ⟨a, k, t⟩
  obtain rfl : t = t₁ := pt_eq _ _
  rcases edge_cases a with ha | ⟨ha0, ha1⟩
  · have : a = (Δ[1] : SSet.{u}).σ 0 (stdSimplex.obj₀Equiv.symm (a 0)) := by
      apply SSet.stdSimplex.ext
      intro i; fin_cases i
      · rfl
      · exact ha.symm
    rw [this]
    exact hc _ _
  · have ha' : a = ι₁ := SSet.stdSimplex.ext _ _ fun i => by
      fin_cases i
      · exact ha0
      · exact ha1
    subst ha'
    have hT : G.app _ (triTwo k) = G'.app _ (triTwo k) := nerve_eq_of_δ
      (by rw [δ_app, δ_app, triTwo_δ₂]; exact he _)
      (by rw [δ_app, δ_app, triTwo_δ₀]; exact hc _ _)
    have := (δ_app G 1 _).symm.trans ((congrArg ((nerve C).δ 1) hT).trans (δ_app G' 1 _))
    rwa [triTwo_δ₁] at this

/-- A vertex of the cocone space `coconeSpace p` is determined by its apex and legs. -/
theorem coconeSpace_vertex_ext {K : SSet.{u}} {p : K ⟶ nerve C} {d d' : (coconeSpace p) _⦋0⦌}
    (ha : coconeApex d = coconeApex d')
    (hl : ∀ x : K _⦋0⦌, (simplexLegs d).app _
      ((ι₁, (K.σ 0 x, t₁)) : ((Δ[1] : SSet.{u}) ⊗ (K ⊗ Δ[0])) _⦋1⦌) =
        (simplexLegs d').app _ (ι₁, (K.σ 0 x, t₁))) : d = d' := by
  have hG : simplexLegs d = simplexLegs d' := by
    refine nerve_hom_ext_faces₀ _ _ (fun v k => ?_) hl
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
    fin_cases i
    · exact (simplexLegs_app_zero d k).trans (simplexLegs_app_zero d' k).symm
    · exact (simplexLegs_app_one d k).trans
        ((congrArg _ ha).trans (simplexLegs_app_one d' k).symm)
  apply SSet.yonedaEquiv.symm.injective
  apply pullback.hom_ext
  · rw [← yonedaEquiv_symm_app_eq, ← yonedaEquiv_symm_app_eq]
    exact (expIhom K _).Φ.injective ((expSHom Δ[1] _).Φ.injective hG)
  · rw [← yonedaEquiv_symm_app_eq, ← yonedaEquiv_symm_app_eq]
    exact congrArg SSet.yonedaEquiv.symm ha

/-- The span object at a vertex of the horn. -/
theorem spanObj_hv {i : Fin 3} {v : (Λ[2, 0] : SSet.{u}) _⦋0⦌}
    (h : v.1 = stdSimplex.obj₀Equiv.symm i) : spanObj (stdSimplex.obj₀Equiv v.1) = spanObj i := by
  rw [h]
  exact congrArg spanObj (stdSimplex.obj₀Equiv.{u}.apply_symm_apply i)

/-- `hv₀` is the vertex `0`. -/
theorem hv₀_val : (hv₀.{u}).1 = stdSimplex.obj₀Equiv.symm 0 :=
  SSet.stdSimplex.ext _ _ fun j => by fin_cases j; rfl

/-- `hv₁` is the vertex `1`. -/
theorem hv₁_val : (hv₁.{u}).1 = stdSimplex.obj₀Equiv.symm 1 :=
  SSet.stdSimplex.ext _ _ fun j => by fin_cases j; rfl

/-- `hv₂` is the vertex `2`. -/
theorem hv₂_val : (hv₂.{u}).1 = stdSimplex.obj₀Equiv.symm 2 :=
  SSet.stdSimplex.ext _ _ fun j => by fin_cases j; rfl

/-- Every vertex of the cocone space of a span in `nerve C` is the cocone of a pushout cocone. -/
theorem coconeVertex_coconeOfVertex
    (d : (coconeSpace (hornSpan.{u} (edgeOf gpp) (edgeOf fpp))) _⦋0⦌) :
    coconeVertex (coconeOfVertex d) = d := by
  refine coconeSpace_vertex_ext ((coconeApex_coconeVertex _).trans
    (nerveEquiv.symm_apply_apply _)) fun v => ?_
  rw [coconeVertex_leg]
  rcases horn_vertex v with rfl | rfl | rfl
  · rw [spanObj_hv hv₀_val]
    refine ((congrArg ComposableArrows.mk₁ (PushoutCocone.condition_zero _)).trans
      ((congrArg ComposableArrows.mk₁ (legEdge_comm d hornSpan_app_ι₀₁)).trans
        (edge_mk₁ (baseEdge d hornSpan_app_ι₀₁)).symm)).trans ?_
    exact legTriTwo_δ₂ d (SSet.yonedaEquiv horn₂₀.ι₀₁)
  · rw [spanObj_hv hv₁_val]
    refine (edge_mk₁ (legEdge d hornSpan_app_ι₀₁)).symm.trans ?_
    exact (δ_app (simplexLegs d) 0 (triOne (SSet.yonedaEquiv horn₂₀.ι₀₁))).trans
      (congrArg _ (triOne_δ₀ _))
  · rw [spanObj_hv hv₂_val]
    refine (edge_mk₁ (legEdge d hornSpan_app_ι₀₂)).symm.trans ?_
    exact (δ_app (simplexLegs d) 0 (triOne (SSet.yonedaEquiv horn₂₀.ι₀₂))).trans
      (congrArg _ (triOne_δ₀ _))

/-- The simplicial set `Δ¹ × (Λ[2, 0] × Δ¹)` carrying the legs of an edge of a cocone space. -/
abbrev EShape : SSet.{u} := (Δ[1] : SSet.{u}) ⊗ ((Λ[2, 0] : SSet.{u}) ⊗ Δ[1])

/-- The cocone coordinate of `(a, t)`: `0` the span, `1` the source apex, `2` the target apex. -/
def psi (a t : Fin 2) : Fin 3 := if a = 0 then 0 else if t = 0 then 1 else 2

/-- `psi` is monotone. -/
theorem psi_mono : ∀ a a' t t' : Fin 2, a ≤ a' → t ≤ t' → psi a t ≤ psi a' t' := by
  unfold psi; decide

/-- `psi 1 t` is an apex coordinate. -/
theorem psi_one_ne (t : Fin 2) : psi 1 t ≠ 0 := by
  fin_cases t <;> decide

/-- The coordinate of a vertex of `EShape` in `Fin 3 × WalkingSpan`. -/
def eCoord (v : EShape.{u} _⦋0⦌) : Fin 3 × WalkingSpan :=
  (psi (stdSimplex.obj₀Equiv v.1) (stdSimplex.obj₀Equiv v.2.2),
    spanObj (stdSimplex.obj₀Equiv v.2.1.1))

/-- The endpoints of an edge of `EShape` are ordered and joined in the horn. -/
theorem eAllowed (s : EShape.{u} _⦋1⦌) :
    (eCoord (EShape.δ 1 s)).1 ≤ (eCoord (EShape.δ 0 s)).1 ∧
      SpanAllowed (stdSimplex.obj₀Equiv (EShape.δ 1 s).2.1.1)
        (stdSimplex.obj₀Equiv (EShape.δ 0 s).2.1.1) := by
  obtain ⟨a, k, b⟩ := s
  have h := allowed_of_simplex.{u} ((a, (k, t₁)) : LegShape.{u} _⦋1⦌)
  exact ⟨psi_mono _ _ _ _ h.1 (stdSimplex.monotone_apply b (Fin.zero_le 1)), h.2⟩

/-- The morphism of `Fin 3 × WalkingSpan` of an edge of `EShape`. -/
def eHom {v w : EShape.{u} _⦋0⦌} (e : Edge v w) : eCoord v ⟶ eCoord w := by
  have h := eAllowed e.edge
  rw [e.src_eq, e.tgt_eq] at h
  exact (homOfLE h.1, spanHom _ _ h.2)

/-- `Fin 3 × WalkingSpan` is thin. -/
scoped instance subsingleton_hom_three (a b : Fin 3 × WalkingSpan) : Subsingleton (a ⟶ b) :=
  ⟨fun _ _ => Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)⟩

/-- The map `EShape ⟶ N C` of a functor `Fin 3 × WalkingSpan ⥤ C`. -/
def eMap (F : Fin 3 × WalkingSpan ⥤ C) : EShape.{u} ⟶ nerve C :=
  nerveLift (Truncated.HomotopyCategory.lift (fun v => F.obj (eCoord v))
    (fun e => F.map (eHom (Edge.ofTruncated (X := EShape) e)))
    (fun _ => (congrArg F.map (Subsingleton.elim _ _)).trans (F.map_id _))
    (fun _ => (F.map_comp _ _).symm.trans (congrArg F.map (Subsingleton.elim _ _))))

/-- `eMap F` on an edge is the morphism of `F` along it. -/
theorem eMap_app_one (F : Fin 3 × WalkingSpan ⥤ C) (s : EShape.{u} _⦋1⦌) :
    (eMap F).app _ s = ComposableArrows.mk₁ (F.map (eHom (Edge.mk' s))) := by
  rw [eMap, nerveLift_app_one]
  refine congrArg _ ?_
  exact Category.id_comp _

/-- `eMap F` on a vertex is the object of `F` at it. -/
theorem eMap_app_zero (F : Fin 3 × WalkingSpan ⥤ C) (v : EShape.{u} _⦋0⦌) :
    (eMap F).app _ v = nerveEquiv.symm (F.obj (eCoord v)) := by
  rw [eMap, nerveLift_app_zero]
  rfl

/-- The functor `Fin 3 × WalkingSpan ⥤ C` of a morphism `m` of pushout cocones. -/
def edgeFunctor (s s' : PushoutCocone gpp fpp) (m : s.pt ⟶ s'.pt) : Fin 3 × WalkingSpan ⥤ C :=
  Functor.uncurry.obj (ComposableArrows.mk₂ s.ι ((Functor.const WalkingSpan).map m))

/-- On the source face the edge functor is the cocone functor of `s`. -/
theorem edgeFunctor_src (s s' : PushoutCocone gpp fpp) (m : s.pt ⟶ s'.pt)
    (p q : Fin 2 × WalkingSpan)
    (f : ((psi p.1 0, p.2) : Fin 3 × WalkingSpan) ⟶ (psi q.1 0, q.2)) (f' : p ⟶ q) :
    ComposableArrows.mk₁ ((edgeFunctor s s' m).map f) =
      ComposableArrows.mk₁ ((coconeFunctor s).map f') := by
  obtain ⟨p₁, p₂⟩ := p
  obtain ⟨q₁, q₂⟩ := q
  obtain ⟨f₁, f₂⟩ := f
  obtain ⟨f₁', f₂'⟩ := f'
  obtain rfl : f₂ = f₂' := Subsingleton.elim _ _
  have h := leOfHom f₁'
  revert f₁ f₁'
  fin_cases p₁ <;> fin_cases q₁ <;> intro f₁ f₁' <;> first | rfl | exact absurd h (by simp)

/-- On the target face the edge functor is the cocone functor of `s'`. -/
theorem edgeFunctor_tgt (s s' : PushoutCocone gpp fpp) (m : s.pt ⟶ s'.pt)
    (hm : s.ι ≫ (Functor.const WalkingSpan).map m = s'.ι) (p q : Fin 2 × WalkingSpan)
    (f : ((psi p.1 1, p.2) : Fin 3 × WalkingSpan) ⟶ (psi q.1 1, q.2)) (f' : p ⟶ q) :
    ComposableArrows.mk₁ ((edgeFunctor s s' m).map f) =
      ComposableArrows.mk₁ ((coconeFunctor s').map f') := by
  obtain ⟨p₁, p₂⟩ := p
  obtain ⟨q₁, q₂⟩ := q
  obtain ⟨f₁, f₂⟩ := f
  obtain ⟨f₁', f₂'⟩ := f'
  obtain rfl : f₂ = f₂' := Subsingleton.elim _ _
  have h := leOfHom f₁'
  revert f₁ f₁'
  fin_cases p₁ <;> fin_cases q₁ <;> intro f₁ f₁'
  · rfl
  · show ComposableArrows.mk₁ ((s.ι ≫ (Functor.const WalkingSpan).map m).app p₂ ≫ _) = _
    rw [hm]
    rfl
  · exact absurd h (by simp)
  · rfl

/-- Away from the span the edge functor depends only on the cocone coordinates. -/
theorem edgeFunctor_apex (s s' : PushoutCocone gpp fpp) (m : s.pt ⟶ s'.pt)
    (p q p' q' : Fin 3 × WalkingSpan) (hp : p.1 = p'.1) (hq : q.1 = q'.1) (h0 : p.1 ≠ 0)
    (f : p ⟶ q) (f' : p' ⟶ q') :
    ComposableArrows.mk₁ ((edgeFunctor s s' m).map f) =
      ComposableArrows.mk₁ ((edgeFunctor s s' m).map f') := by
  obtain ⟨p₁, p₂⟩ := p
  obtain ⟨q₁, q₂⟩ := q
  obtain ⟨p₁', p₂'⟩ := p'
  obtain ⟨q₁', q₂'⟩ := q'
  obtain rfl : p₁ = p₁' := hp
  obtain rfl : q₁ = q₁' := hq
  obtain ⟨f₁, f₂⟩ := f
  obtain ⟨f₁', f₂'⟩ := f'
  have h := leOfHom f₁
  revert f₁ f₁' h0
  fin_cases p₁
  · intro h0
    exact absurd rfl h0
  all_goals fin_cases q₁ <;> intro h0 f₁ f₁' <;> first | rfl | (exact absurd h (by simp))

/-- `edgeFunctor_src` with the endpoints given by equations. -/
theorem edgeFunctor_src' (s s' : PushoutCocone gpp fpp) (m : s.pt ⟶ s'.pt)
    {a b : Fin 3 × WalkingSpan} {p q : Fin 2 × WalkingSpan} (f : a ⟶ b) (f' : p ⟶ q)
    (ha : a = (psi p.1 0, p.2)) (hb : b = (psi q.1 0, q.2)) :
    ComposableArrows.mk₁ ((edgeFunctor s s' m).map f) =
      ComposableArrows.mk₁ ((coconeFunctor s).map f') := by
  subst ha hb
  exact edgeFunctor_src s s' m p q f f'

/-- `edgeFunctor_tgt` with the endpoints given by equations. -/
theorem edgeFunctor_tgt' (s s' : PushoutCocone gpp fpp) (m : s.pt ⟶ s'.pt)
    (hm : s.ι ≫ (Functor.const WalkingSpan).map m = s'.ι)
    {a b : Fin 3 × WalkingSpan} {p q : Fin 2 × WalkingSpan} (f : a ⟶ b) (f' : p ⟶ q)
    (ha : a = (psi p.1 1, p.2)) (hb : b = (psi q.1 1, q.2)) :
    ComposableArrows.mk₁ ((edgeFunctor s s' m).map f) =
      ComposableArrows.mk₁ ((coconeFunctor s').map f') := by
  subst ha hb
  exact edgeFunctor_tgt s s' m hm p q f f'

/-- The apex edge `{1} × {0} × Δ¹` of `EShape`. -/
def apexIncl : (Δ[1] : SSet.{u}) ⟶ EShape.{u} :=
  lift (const v₁) (lift (const hv₀) (𝟙 _))

/-- A map `Δ¹ × (K × A) ⟶ N C` restricting to the diagram at `0` and to an apex map at `1` gives
a map `A ⟶ coconeSpace p`. -/
theorem cocone_cond {K A : SSet.{u}} {p : K ⟶ nerve C}
    (G : (Δ[1] : SSet.{u}) ⊗ (K ⊗ A) ⟶ nerve C) (ap : A ⟶ nerve C)
    (h₀ : ((const (stdSimplex.obj₀Equiv.symm 0 : (Δ[1] : SSet.{u}) _⦋0⦌) :
      (Δ[0] : SSet.{u}) ⟶ Δ[1]) ▷ (K ⊗ A)) ≫ G = snd _ _ ≫ fst _ _ ≫ p)
    (h₁ : ((const (stdSimplex.obj₀Equiv.symm 1 : (Δ[1] : SSet.{u}) _⦋0⦌) :
      (Δ[0] : SSet.{u}) ⟶ Δ[1]) ▷ (K ⊗ A)) ≫ G = snd _ _ ≫ snd _ _ ≫ ap) :
    (expIhom K _).Φ.symm ((expSHom Δ[1] (nerve C)).Φ.symm G) ≫
        lift ((ihom K).map ((nerve C).evVertex 0)) ((ihom K).map ((nerve C).evVertex 1)) =
      ap ≫ lift (const (diagramVertex (p ≫ (nerve C).toEHomStdSimplexZero)))
        (curry (snd K (nerve C) ≫ (nerve C).toEHomStdSimplexZero)) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [Category.assoc, lift_fst, comp_const]
    apply (expIhom _ _).Φ.injective
    apply (expSHom _ _).Φ.injective
    rw [uncurry_comp_map, expSHom_evVertex, Equiv.apply_symm_apply, Equiv.apply_symm_apply, h₀,
      ← comp_const (stdSimplex.isTerminalObj₀.from A),
      show (const (diagramVertex (p ≫ (nerve C).toEHomStdSimplexZero)) :
        (Δ[0] : SSet.{u}) ⟶ _) =
        SSet.yonedaEquiv.symm (diagramVertex (p ≫ (nerve C).toEHomStdSimplexZero)) from
        SSet.yonedaEquiv.injective (by rw [SSet.yonedaEquiv_const, Equiv.apply_symm_apply]),
      (expIhom _ _).nat, diagramVertex, Equiv.symm_apply_apply]
    show _ = (expSHom _ _).Φ (_ ≫ uncurry (curry _))
    rw [uncurry_curry, ← Category.assoc, ← Category.assoc, (expSHom _ _).nat, (expSHom _ _).nat,
      expSHom_toEHom]
    simp only [Category.assoc, whiskerLeft_snd_assoc, whiskerLeft_snd, whiskerLeft_fst]
  · simp only [Category.assoc, lift_snd]
    apply (expIhom _ _).Φ.injective
    apply (expSHom _ _).Φ.injective
    rw [uncurry_comp_map, expSHom_evVertex, Equiv.apply_symm_apply, Equiv.apply_symm_apply, h₁,
      (expIhom _ _).nat]
    show _ = (expSHom _ _).Φ (_ ≫ uncurry (curry _))
    rw [uncurry_curry, (expSHom _ _).nat, (expSHom _ _).nat, expSHom_toEHom]
    simp only [whiskerLeft_snd_assoc, whiskerLeft_snd]

/-- At the span end the edge map is the span. -/
theorem eFace_zero (s s' : PushoutCocone gpp fpp) (m : s.pt ⟶ s'.pt) :
    ((const (stdSimplex.obj₀Equiv.symm 0 : (Δ[1] : SSet.{u}) _⦋0⦌) :
      (Δ[0] : SSet.{u}) ⟶ Δ[1]) ▷ ((Λ[2, 0] : SSet.{u}) ⊗ Δ[1])) ≫
        eMap (edgeFunctor s s' m) =
      snd _ _ ≫ fst _ _ ≫ hornSpan.{u} (edgeOf gpp) (edgeOf fpp) := by
  rw [← legsMap_restrict_zero s]
  apply esep_nerve C
  intro z
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply]
  rw [eMap_app_one, legsMap_app_one]
  obtain ⟨t, k, b⟩ := z
  exact edgeFunctor_src' s s' m _ _ (by rfl) (by rfl)

/-- At the apex end the edge map is its apex edge. -/
theorem eFace_one (s s' : PushoutCocone gpp fpp) (m : s.pt ⟶ s'.pt) :
    ((const (stdSimplex.obj₀Equiv.symm 1 : (Δ[1] : SSet.{u}) _⦋0⦌) :
      (Δ[0] : SSet.{u}) ⟶ Δ[1]) ▷ ((Λ[2, 0] : SSet.{u}) ⊗ Δ[1])) ≫
        eMap (edgeFunctor s s' m) =
      snd _ _ ≫ snd _ _ ≫ apexIncl ≫ eMap (edgeFunctor s s' m) := by
  apply esep_nerve C
  intro z
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply]
  rw [eMap_app_one, eMap_app_one]
  obtain ⟨t, k, b⟩ := z
  exact edgeFunctor_apex s s' m _ _ _ _ (by rfl) (by rfl) (fun h => psi_one_ne _ h) _ _

/-- The legs and apex of an edge of the cocone space of a morphism of pushout cocones. -/
def edgeLift (s s' : PushoutCocone gpp fpp) (m : s.pt ⟶ s'.pt) :
    (Δ[1] : SSet.{u}) ⟶ coconeSpace (hornSpan.{u} (edgeOf gpp) (edgeOf fpp)) :=
  pullback.lift ((expIhom _ _).Φ.symm ((expSHom Δ[1] (nerve C)).Φ.symm
      (eMap (edgeFunctor s s' m))))
    (apexIncl ≫ eMap (edgeFunctor s s' m))
    (cocone_cond _ _ (eFace_zero s s' m) (eFace_one s s' m))

/-- The legs of `edgeLift` are `eMap` of the edge functor. -/
theorem simplexLegs_edgeLift (s s' : PushoutCocone gpp fpp) (m : s.pt ⟶ s'.pt) :
    simplexLegs (SSet.yonedaEquiv (edgeLift s s' m)) = eMap (edgeFunctor s s' m) := by
  rw [simplexLegs, edgeLift, ← SSet.yonedaEquiv_comp, pullback.lift_fst, Equiv.symm_apply_apply,
    Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- The apexes of the ends of `edgeLift`. -/
theorem coconeApex_edgeLift (s s' : PushoutCocone gpp fpp) (m : s.pt ⟶ s'.pt) (i : Fin 2) :
    coconeApex ((coconeSpace _).δ i (SSet.yonedaEquiv (edgeLift s s' m))) =
      (eMap (edgeFunctor s s' m)).app _ (EShape.δ i (apexIncl.app _ ι₁)) := by
  rw [coconeApex, ← δ_app, ← SSet.yonedaEquiv_comp, edgeLift, pullback.lift_snd,
    SSet.yonedaEquiv_comp, δ_app]
  rfl

/-- The edge `coconeVertex s ⟶ coconeVertex s'` of a morphism of pushout cocones. -/
def coconeEdge (s s' : PushoutCocone gpp fpp) (m : s.pt ⟶ s'.pt)
    (hm : s.ι ≫ (Functor.const WalkingSpan).map m = s'.ι) :
    (coconeSpace (hornSpan.{u} (edgeOf gpp) (edgeOf fpp))).Edge (coconeVertex s)
      (coconeVertex s') :=
  Edge.mk (SSet.yonedaEquiv (edgeLift s s' m))
    (by
      refine coconeSpace_vertex_ext ?_ fun v => ?_
      · rw [coconeApex_edgeLift, eMap_app_zero, coconeApex_coconeVertex]
        rfl
      · have : simplexLegs ((coconeSpace _).δ 1 (SSet.yonedaEquiv (edgeLift s s' m))) =
            simplexLegs (coconeVertex s) := by
          rw [simplexLegs_coconeVertex]
          refine (simplexLegs_map (SimplexCategory.δ 1) _).trans ?_
          rw [simplexLegs_edgeLift]
          apply esep_nerve C
          intro z
          rw [NatTrans.comp_app, ConcreteCategory.comp_apply, eMap_app_one, legsMap_app_one]
          obtain ⟨a, k, t⟩ := z
          obtain rfl : t = t₁ := pt_eq _ _
          exact edgeFunctor_src' s s' m _ _ (by rfl) (by rfl)
        rw [this])
    (by
      refine coconeSpace_vertex_ext ?_ fun v => ?_
      · rw [coconeApex_edgeLift, eMap_app_zero, coconeApex_coconeVertex]
        rfl
      · have : simplexLegs ((coconeSpace _).δ 0 (SSet.yonedaEquiv (edgeLift s s' m))) =
            simplexLegs (coconeVertex s') := by
          rw [simplexLegs_coconeVertex]
          refine (simplexLegs_map (SimplexCategory.δ 0) _).trans ?_
          rw [simplexLegs_edgeLift]
          apply esep_nerve C
          intro z
          rw [NatTrans.comp_app, ConcreteCategory.comp_apply, eMap_app_one, legsMap_app_one]
          obtain ⟨a, k, t⟩ := z
          exact edgeFunctor_tgt' s s' m hm _ _ (by rfl) (by rfl)
        rw [this])

/-- The legs of an `n`-simplex of the cocone space at the apex end `1`. -/
theorem simplexLegs_face_one_gen {K : SSet.{u}} {p : K ⟶ nerve C} {n : ℕ}
    (e : (coconeSpace p) _⦋n⦌) :
    ((const (stdSimplex.obj₀Equiv.symm 1 : (Δ[1] : SSet.{u}) _⦋0⦌) :
      (Δ[0] : SSet.{u}) ⟶ Δ[1]) ▷ (K ⊗ Δ[n])) ≫ simplexLegs e =
      snd _ _ ≫ snd _ _ ≫
        SSet.yonedaEquiv.symm ((pullback.snd _ _ : coconeSpace p ⟶ _).app _ e) := by
  rw [simplexLegs_face]
  have h := congrArg (· ≫ snd _ _) (simplexLegs_cond e)
  simp only [Category.assoc, lift_snd] at h
  rw [h]
  show (expSHom _ _).Φ (uncurry (_ ≫ curry _)) = _
  rw [uncurry_natural_left, uncurry_curry, ← Category.assoc, whiskerLeft_snd,
    (expSHom _ _).nat, expSHom_toEHom, whiskerLeft_snd]

/-- The legs of an `n`-simplex of the cocone space at the diagram end `0`. -/
theorem simplexLegs_face_zero_gen {K : SSet.{u}} {p : K ⟶ nerve C} {n : ℕ}
    (e : (coconeSpace p) _⦋n⦌) :
    ((const (stdSimplex.obj₀Equiv.symm 0 : (Δ[1] : SSet.{u}) _⦋0⦌) :
      (Δ[0] : SSet.{u}) ⟶ Δ[1]) ▷ (K ⊗ Δ[n])) ≫ simplexLegs e = snd _ _ ≫ fst _ _ ≫ p := by
  rw [simplexLegs_face]
  have h := congrArg (· ≫ fst _ _) (simplexLegs_cond e)
  simp only [Category.assoc, lift_fst, comp_const] at h
  rw [h, ← comp_const (stdSimplex.isTerminalObj₀.from _),
    show (const (diagramVertex (p ≫ (nerve C).toEHomStdSimplexZero)) :
        (Δ[0] : SSet.{u}) ⟶ _) =
        SSet.yonedaEquiv.symm (diagramVertex (p ≫ (nerve C).toEHomStdSimplexZero)) from
        SSet.yonedaEquiv.injective (by rw [SSet.yonedaEquiv_const, Equiv.apply_symm_apply]),
    (expIhom _ _).nat, diagramVertex, Equiv.symm_apply_apply]
  show (expSHom _ _).Φ (_ ≫ uncurry (curry _)) = _
  rw [uncurry_curry, ← Category.assoc, ← Category.assoc, (expSHom _ _).nat, expSHom_toEHom,
    whiskerLeft_snd, whiskerLeft_fst]

/-- The apex edge of an edge of the cocone space between pushout cocones. -/
def apexEdge {s s' : PushoutCocone gpp fpp}
    (E : (coconeSpace (hornSpan.{u} (edgeOf gpp) (edgeOf fpp))).Edge (coconeVertex s)
      (coconeVertex s')) :
    (nerve C).Edge (nerveEquiv.symm s.pt) (nerveEquiv.symm s'.pt) :=
  by
  refine Edge.mk ((pullback.snd _ _ :
    coconeSpace (hornSpan.{u} (edgeOf gpp) (edgeOf fpp)) ⟶ _).app _ E.edge) ?_ ?_
  · rw [δ_app, E.src_eq]
    exact coconeApex_coconeVertex s
  · rw [δ_app, E.tgt_eq]
    exact coconeApex_coconeVertex s'

/-- A simplicial identity on `1`-simplices. -/
theorem sδσ₂₀' {X : SSet.{u}} (y : X _⦋1⦌) : X.δ 2 (X.σ 0 y) = X.σ 0 (X.δ 1 y) :=
  map_map_swap _ _ _ _ sδσ₂₀ y

/-- A simplicial identity on `1`-simplices. -/
theorem δ_σ₁_two {X : SSet.{u}} (y : X _⦋1⦌) : X.δ 2 (X.σ 1 y) = y :=
  map_map_id _ _ sδσ₂₁ y

/-- A simplicial identity on `1`-simplices. -/
theorem sδσ₀₁' {X : SSet.{u}} (y : X _⦋1⦌) : X.δ 0 (X.σ 1 y) = X.σ 0 (X.δ 0 y) :=
  map_map_swap _ _ _ _ sδσ₀₁ y

/-- The apex edge `m` of an edge out of the cocone of `s` satisfies `s.ι ≫ m = s'.ι`. -/
theorem apexEdge_comp {s s' : PushoutCocone gpp fpp}
    (E : (coconeSpace (hornSpan.{u} (edgeOf gpp) (edgeOf fpp))).Edge (coconeVertex s)
      (coconeVertex s'))
    (v : (Λ[2, 0] : SSet.{u}) _⦋0⦌) {X : C}
    (hv : (hornSpan.{u} (edgeOf gpp) (edgeOf fpp)).app _ v = nerveEquiv.symm X)
    (φ : X ⟶ s.pt) (φ' : X ⟶ s'.pt)
    (hφ : ComposableArrows.mk₁ (s.ι.app (spanObj (stdSimplex.obj₀Equiv v.1))) =
      (ComposableArrows.mk₁ φ : ComposableArrows C 1))
    (hφ' : ComposableArrows.mk₁ (s'.ι.app (spanObj (stdSimplex.obj₀Equiv v.1))) =
      (ComposableArrows.mk₁ φ' : ComposableArrows C 1)) :
    φ ≫ nerve.homEquiv (apexEdge E) = φ' := by
  let Λ' := (Λ[2, 0] : SSet.{u})
  let G := simplexLegs E.edge
  let T₁ : ((Δ[1] : SSet.{u}) ⊗ (Λ' ⊗ Δ[1])) _⦋2⦌ :=
    ((Δ[1] : SSet.{u}).σ 1 ι₁, (Λ'.σ 0 (Λ'.σ 0 v), (Δ[1] : SSet.{u}).σ 0 ι₁))
  let T₂ : ((Δ[1] : SSet.{u}) ⊗ (Λ' ⊗ Δ[1])) _⦋2⦌ :=
    ((Δ[1] : SSet.{u}).σ 0 ι₁, (Λ'.σ 0 (Λ'.σ 0 v), (Δ[1] : SSet.{u}).σ 1 ι₁))
  have e01 : ((Δ[1] : SSet.{u}).σ 0 v₀) =
      (SSet.stdSimplex.map (SimplexCategory.δ (1 : Fin 2))).app _ t₁ :=
    SSet.stdSimplex.ext _ _ fun i => by fin_cases i <;> rfl
  have e11 : ((Δ[1] : SSet.{u}).σ 0 v₁) =
      (SSet.stdSimplex.map (SimplexCategory.δ (0 : Fin 2))).app _ t₁ :=
    SSet.stdSimplex.ext _ _ fun i => by fin_cases i <;> rfl
  have hsrc : G.app _ (ι₁, (Λ'.σ 0 v, (Δ[1] : SSet.{u}).σ 0 v₀)) = ComposableArrows.mk₁ φ := by
    rw [e01, ← hφ, ← coconeVertex_leg s v, ← E.src_eq]
    exact congrArg (fun H => H.app _ ((ι₁, (Λ'.σ 0 v, t₁)) : LegShape.{u} _⦋1⦌))
      (simplexLegs_map (SimplexCategory.δ 1) E.edge).symm
  have htgt : G.app _ (ι₁, (Λ'.σ 0 v, (Δ[1] : SSet.{u}).σ 0 v₁)) = ComposableArrows.mk₁ φ' := by
    rw [e11, ← hφ', ← coconeVertex_leg s' v, ← E.tgt_eq]
    exact congrArg (fun H => H.app _ ((ι₁, (Λ'.σ 0 v, t₁)) : LegShape.{u} _⦋1⦌))
      (simplexLegs_map (SimplexCategory.δ 0) E.edge).symm
  have hap : G.app _ ((Δ[1] : SSet.{u}).σ 0 v₁, (Λ'.σ 0 v, ι₁)) =
      ComposableArrows.mk₁ (nerve.homEquiv (apexEdge E)) := by
    rw [← edge_mk₁, ← const_app_one v₁ t₁]
    refine (congrArg (fun H => H.app _ ((t₁, (Λ'.σ 0 v, ι₁)) :
      ((Δ[0] : SSet.{u}) ⊗ (Λ' ⊗ Δ[1])) _⦋1⦌)) (simplexLegs_face_one_gen E.edge)).trans ?_
    exact yonedaEquiv_symm_app_ι₁ (A := nerve C) ((pullback.snd _ _ :
      coconeSpace (hornSpan.{u} (edgeOf gpp) (edgeOf fpp)) ⟶ _).app _ E.edge)
  have hdia : G.app _ ((Δ[1] : SSet.{u}).σ 0 v₀, (Λ'.σ 0 v, ι₁)) =
      ComposableArrows.mk₁ (𝟙 X) := by
    rw [← const_app_one v₀ t₁, ← nerve.σ_zero_nerveEquiv_symm, ← hv]
    refine (congrArg (fun H => H.app _ ((t₁, (Λ'.σ 0 v, ι₁)) :
      ((Δ[0] : SSet.{u}) ⊗ (Λ' ⊗ Δ[1])) _⦋1⦌)) (simplexLegs_face_zero_gen E.edge)).trans ?_
    exact NatTrans.naturality_apply (hornSpan.{u} (edgeOf gpp) (edgeOf fpp))
      (SimplexCategory.σ (0 : Fin 1)).op v
  have f2T1 : ((Δ[1] : SSet.{u}) ⊗ (Λ' ⊗ Δ[1])).δ 2 T₁ =
      (ι₁, (Λ'.σ 0 v, (Δ[1] : SSet.{u}).σ 0 v₀)) :=
    Prod.ext (map_map_id (X := (Δ[1] : SSet.{u})) _ _ sδσ₂₁ ι₁)
      (Prod.ext ((sδσ₂₀' (X := Λ') (Λ'.σ 0 v)).trans (congrArg _ (δ_σ_zero 1 v)))
        ((sδσ₂₀' (X := (Δ[1] : SSet.{u})) ι₁).trans (congrArg _ δ_one_ι₁)))
  have f0T1 : ((Δ[1] : SSet.{u}) ⊗ (Λ' ⊗ Δ[1])).δ 0 T₁ =
      ((Δ[1] : SSet.{u}).σ 0 v₁, (Λ'.σ 0 v, ι₁)) :=
    Prod.ext ((sδσ₀₁' (X := (Δ[1] : SSet.{u})) ι₁).trans (congrArg _ δ_zero_ι₁))
      (Prod.ext (map_map_id (X := Λ') _ _ sδσ₀₀ (Λ'.σ 0 v))
        (map_map_id (X := (Δ[1] : SSet.{u})) _ _ sδσ₀₀ ι₁))
  have f2T2 : ((Δ[1] : SSet.{u}) ⊗ (Λ' ⊗ Δ[1])).δ 2 T₂ =
      ((Δ[1] : SSet.{u}).σ 0 v₀, (Λ'.σ 0 v, ι₁)) :=
    Prod.ext ((sδσ₂₀' (X := (Δ[1] : SSet.{u})) ι₁).trans (congrArg _ δ_one_ι₁))
      (Prod.ext ((sδσ₂₀' (X := Λ') (Λ'.σ 0 v)).trans (congrArg _ (δ_σ_zero 1 v)))
        (map_map_id (X := (Δ[1] : SSet.{u})) _ _ sδσ₂₁ ι₁))
  have f0T2 : ((Δ[1] : SSet.{u}) ⊗ (Λ' ⊗ Δ[1])).δ 0 T₂ =
      (ι₁, (Λ'.σ 0 v, (Δ[1] : SSet.{u}).σ 0 v₁)) :=
    Prod.ext (map_map_id (X := (Δ[1] : SSet.{u})) _ _ sδσ₀₀ ι₁)
      (Prod.ext (map_map_id (X := Λ') _ _ sδσ₀₀ (Λ'.σ 0 v))
        ((sδσ₀₁' (X := (Δ[1] : SSet.{u})) ι₁).trans (congrArg _ δ_zero_ι₁)))
  have f1 : ((Δ[1] : SSet.{u}) ⊗ (Λ' ⊗ Δ[1])).δ 1 T₁ = ((Δ[1] : SSet.{u}) ⊗ (Λ' ⊗ Δ[1])).δ 1 T₂ :=
    Prod.ext ((map_map_id (X := (Δ[1] : SSet.{u})) _ _ sδσ₁₁ ι₁).trans
        (map_map_id (X := (Δ[1] : SSet.{u})) _ _ sδσ₁₀ ι₁).symm)
      (Prod.ext rfl ((map_map_id (X := (Δ[1] : SSet.{u})) _ _ sδσ₁₀ ι₁).trans
        (map_map_id (X := (Δ[1] : SSet.{u})) _ _ sδσ₁₁ ι₁).symm))
  have h₁ := nerve_δ₁_eq (σ := G.app _ T₁)
    ((δ_app G 2 T₁).trans ((congrArg (G.app _) f2T1).trans hsrc))
    ((δ_app G 0 T₁).trans ((congrArg (G.app _) f0T1).trans hap))
  have h₂ := nerve_δ₁_eq (σ := G.app _ T₂)
    ((δ_app G 2 T₂).trans ((congrArg (G.app _) f2T2).trans hdia))
    ((δ_app G 0 T₂).trans ((congrArg (G.app _) f0T2).trans htgt))
  have h₁₂ : (nerve C).δ 1 (G.app _ T₁) = (nerve C).δ 1 (G.app _ T₂) :=
    (δ_app G 1 T₁).trans ((congrArg (G.app _) f1).trans (δ_app G 1 T₂).symm)
  have := mk₁_inj (h₁.symm.trans (h₁₂.trans h₂))
  rwa [Category.id_comp] at this

/-- The span at the vertex `1` is `x`. -/
theorem hornSpan_app_hv₁ :
    (hornSpan.{u} (edgeOf gpp) (edgeOf fpp)).app _ hv₁ = nerveEquiv.symm x := by
  rw [← δ_app, hornSpan_app_ι₀₁]
  exact (edgeOf gpp).tgt_eq

/-- The span at the vertex `2` is `y''`. -/
theorem hornSpan_app_hv₂ :
    (hornSpan.{u} (edgeOf gpp) (edgeOf fpp)).app _ hv₂ = nerveEquiv.symm y'' := by
  rw [← δ_app, hornSpan_app_ι₀₂]
  exact (edgeOf fpp).tgt_eq

/-- The cocone of a pushout cocone of `C` is a colimit cocone of `nerve C`. -/
theorem isColimitCocone_coconeVertex (s : PushoutCocone gpp fpp) (hs : IsColimit s) :
    IsColimitCocone (coconeVertex s) := by
  refine isHomInitial_of_esep (esep_coconeSpace _ (esep_nerve C)) _ (fun w E E' => ?_) (fun w => ?_)
  · obtain ⟨s', rfl⟩ : ∃ s' : PushoutCocone gpp fpp, coconeVertex s' = w :=
      ⟨_, coconeVertex_coconeOfVertex w⟩
    apply coconeSpace_edge_ext
    have hm : nerve.homEquiv (apexEdge E) = nerve.homEquiv (apexEdge E') :=
      PushoutCocone.IsColimit.hom_ext hs
        ((apexEdge_comp E hv₁ hornSpan_app_hv₁ s.inl s'.inl rfl rfl).trans
          (apexEdge_comp E' hv₁ hornSpan_app_hv₁ s.inl s'.inl rfl rfl).symm)
        ((apexEdge_comp E hv₂ hornSpan_app_hv₂ s.inr s'.inr rfl rfl).trans
          (apexEdge_comp E' hv₂ hornSpan_app_hv₂ s.inr s'.inr rfl rfl).symm)
    exact (edge_mk₁ (apexEdge E)).trans ((congrArg ComposableArrows.mk₁ hm).trans
      (edge_mk₁ (apexEdge E')).symm)
  · obtain ⟨s', rfl⟩ : ∃ s' : PushoutCocone gpp fpp, coconeVertex s' = w :=
      ⟨_, coconeVertex_coconeOfVertex w⟩
    exact ⟨coconeEdge s s' (hs.desc s') (NatTrans.ext (funext fun j => hs.fac s' j))⟩

/-- `τ₁ : f'' ≫ inr = h`. -/
def sqτ₁ (s : PushoutCocone gpp fpp) :
    Edge.CompStruct (edgeOf fpp) (edgeOf s.inr) (edgeOf (s.ι.app WalkingSpan.zero)) :=
  Edge.CompStruct.mk (ComposableArrows.mk₂ fpp s.inr) (nerve.δ₂_mk₂_eq _ _)
    (nerve.δ₀_mk₂_eq _ _)
    ((nerve.δ₁_mk₂_eq _ _).trans (congrArg ComposableArrows.mk₁
      (by rw [PushoutCocone.condition_zero, s.condition])))

/-- `τ₂ : g'' ≫ inl = h`. -/
def sqτ₂ (s : PushoutCocone gpp fpp) :
    Edge.CompStruct (edgeOf gpp) (edgeOf s.inl) (edgeOf (s.ι.app WalkingSpan.zero)) :=
  Edge.CompStruct.mk (ComposableArrows.mk₂ gpp s.inl) (nerve.δ₂_mk₂_eq _ _)
    (nerve.δ₀_mk₂_eq _ _)
    ((nerve.δ₁_mk₂_eq _ _).trans (congrArg ComposableArrows.mk₁
      (PushoutCocone.condition_zero s).symm))

/-- The legs of `coconeVertex s` are `coconeLegsVertex s`. -/
theorem coconeLegs_coconeVertex (s : PushoutCocone gpp fpp) :
    coconeLegs (coconeVertex s) = coconeLegsVertex s := by
  rw [coconeLegs, coconeVertex, ← SSet.yonedaEquiv_comp, pullback.lift_fst]
  exact SSet.yonedaEquiv.apply_symm_apply _

/-- The square of `coconeVertex s` over an edge of the horn. -/
theorem coconeSquare_coconeVertex (s : PushoutCocone gpp fpp)
    (e : (Δ[1] : SSet.{u}) ⟶ Λ[2, 0]) :
    coconeSquare (coconeVertex s) e =
      (Δ[1] : SSet.{u}) ◁ lift e (stdSimplex.isTerminalObj₀.from _) ≫
        legsMap (coconeFunctor s) := by
  unfold coconeSquare
  rw [coconeLegs_coconeVertex]
  show (expSHom Δ[1] (nerve C)).Φ (_ ≫ (expIhom _ _).Φ _) = _
  rw [(expSHom _ _).nat]
  exact congrArg (_ ≫ ·) (expSHom_coconeLegs s)

/-- The triangles of the square of `coconeVertex s`. -/
theorem squareTriangle_coconeVertex (s : PushoutCocone gpp fpp)
    (e : (Δ[1] : SSet.{u}) ⟶ Λ[2, 0]) (i : Fin 2) :
    squareTriangle (coconeSquare (coconeVertex s) e) i =
      (legsMap (coconeFunctor s)).app _ (SSet.yonedaEquiv (lift
        (SSet.yonedaEquiv.symm (stdSimplex.triangle 0 (1 - i) 1 (Fin.zero_le _) (Fin.le_last _)))
        (SSet.yonedaEquiv.symm (stdSimplex.triangle 0 i 1 (Fin.zero_le _) (Fin.le_last _))) ≫
          (Δ[1] : SSet.{u}) ◁ lift e (stdSimplex.isTerminalObj₀.from _))) := by
  unfold squareTriangle
  rw [coconeSquare_coconeVertex, ← Category.assoc, SSet.yonedaEquiv_comp]

/-- A pushout square of `C` is an `SSet.IsPushoutSquare` of `nerve C`. -/
theorem isPushoutSquare_nerve (s : PushoutCocone gpp fpp) (hs : IsColimit s) :
    IsPushoutSquare (sqτ₁ s) (sqτ₂ s) := by
  refine ⟨coconeVertex s, ?_, ?_, ?_, ?_, isColimitCocone_coconeVertex s hs⟩
  · rw [squareTriangle_coconeVertex]
    apply nerve_eq_of_δ
    · rw [δ_app, legsMap_app_one, (sqτ₂ s).d₂]
      exact congrArg ComposableArrows.mk₁ (coconeFunctor_fst s _)
    · rw [δ_app, legsMap_app_one, (sqτ₂ s).d₀]
      exact congrArg ComposableArrows.mk₁ (coconeFunctor_leg s _ _)
  · rw [squareTriangle_coconeVertex]
    apply nerve_eq_of_δ
    · rw [δ_app, legsMap_app_one, δ_σ₁_two]
      exact congrArg ComposableArrows.mk₁ (coconeFunctor_leg s _ _)
    · rw [δ_app, legsMap_app_one, sδσ₀₁']
      refine (congrArg ComposableArrows.mk₁ (coconeFunctor_apex s _ _ _)).trans ?_
      exact ((congrArg _ (edgeOf (s.ι.app WalkingSpan.zero)).tgt_eq).trans
        (nerve.σ_zero_nerveEquiv_symm _)).symm
  · rw [squareTriangle_coconeVertex]
    apply nerve_eq_of_δ
    · rw [δ_app, legsMap_app_one, (sqτ₁ s).d₂]
      exact congrArg ComposableArrows.mk₁ (coconeFunctor_snd s _)
    · rw [δ_app, legsMap_app_one, (sqτ₁ s).d₀]
      exact congrArg ComposableArrows.mk₁ (coconeFunctor_leg s _ _)
  · rw [squareTriangle_coconeVertex]
    apply nerve_eq_of_δ
    · rw [δ_app, legsMap_app_one, δ_σ₁_two]
      exact congrArg ComposableArrows.mk₁ (coconeFunctor_leg s _ _)
    · rw [δ_app, legsMap_app_one, sδσ₀₁']
      refine (congrArg ComposableArrows.mk₁ (coconeFunctor_apex s _ _ _)).trans ?_
      exact ((congrArg _ (edgeOf (s.ι.app WalkingSpan.zero)).tgt_eq).trans
        (nerve.σ_zero_nerveEquiv_symm _)).symm

end PushoutNerve

/-- In the nerve of a small category with pushouts every span `x ⟵ x'' ⟶ y''` has a pushout
square (the field `exists_pushout` of a Waldhausen ∞-category, without its ingressive
hypothesis). -/
theorem exists_pushout_nerve (C : Type u) [SmallCategory C] [HasPushouts C]
    ⦃x'' x y'' : (nerve C) _⦋0⦌⦄ (f'' : Edge x'' y'') (g'' : Edge x'' x) :
    ∃ (y : (nerve C) _⦋0⦌) (g : Edge y'' y) (f : Edge x y) (h : Edge x'' y)
      (τ₁ : Edge.CompStruct f'' g h) (τ₂ : Edge.CompStruct g'' f h), IsPushoutSquare τ₁ τ₂ := by
  obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective x''
  obtain ⟨b, rfl⟩ := nerveEquiv.symm.surjective x
  obtain ⟨c, rfl⟩ := nerveEquiv.symm.surjective y''
  obtain ⟨fpp, rfl⟩ := nerve.edgeMk_surjective f''
  obtain ⟨gpp, rfl⟩ := nerve.edgeMk_surjective g''
  exact ⟨_, _, _, _, _, _, isPushoutSquare_nerve _ (pushoutIsPushout gpp fpp)⟩

/-- A zero object `z` of a small category gives a zero object of its nerve. -/
theorem exists_zero_nerve (C : Type u) [SmallCategory C] {z : C} (hz : IsZero z) :
    ∃ v, IsZeroVertex (nerve C) v :=
  ⟨nerveEquiv.symm z, isZeroVertex_nerve _ (by rwa [Equiv.apply_symm_apply])⟩

/-- The category of abelian groups (`ℤ`-modules), as a small category in universe `1`. -/
abbrev AbS : Type 1 := AsSmall.{1} (ModuleCat.{0} ℤ)

/-- Abelian groups have pushouts. -/
theorem hasPushouts_ab : HasPushouts AbS :=
  Adjunction.hasColimitsOfShape_of_equivalence (AsSmall.equiv : ModuleCat.{0} ℤ ≌ AbS).inverse

/-- The zero group is a zero object of the small category of abelian groups. -/
theorem isZero_ab : IsZero (AsSmall.up.obj (ModuleCat.of ℤ PUnit) : AbS) :=
  IsZero.of_full_of_faithful_of_isZero (AsSmall.equiv : ModuleCat.{0} ℤ ≌ AbS).inverse _
    (ModuleCat.isZero_of_subsingleton (ModuleCat.of ℤ PUnit))

/-- The nerve of abelian groups has a zero object (the field `exists_zero`). -/
theorem exists_zero_ab : ∃ z, IsZeroVertex (nerve AbS) z :=
  exists_zero_nerve AbS isZero_ab

/-- Every span in the nerve of abelian groups has a pushout square (the field
`exists_pushout`). -/
theorem exists_pushout_ab ⦃x'' x y'' : (nerve AbS) _⦋0⦌⦄ (f'' : Edge x'' y'') (g'' : Edge x'' x) :
    ∃ (y : (nerve AbS) _⦋0⦌) (g : Edge y'' y) (f : Edge x y) (h : Edge x'' y)
      (τ₁ : Edge.CompStruct f'' g h) (τ₂ : Edge.CompStruct g'' f h), IsPushoutSquare τ₁ τ₂ :=
  haveI := hasPushouts_ab
  exists_pushout_nerve AbS f'' g''

end NervePushout
