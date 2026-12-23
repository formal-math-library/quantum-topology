/-
Unit cells of a tricategory over a string of arrows.
-/
import Canon.Lemmas.StatementNotions.SegalTricategory.Triangles

/-!
# Unit cells of a tricategory over a string of arrows

The strings of arrows in a tricategory come with comparisons of identities and with cells that
compare them with the unitors. The unitors lie over a string, and so do all its comparisons.

* `StatementNotions.SegalTricategory.leftTri`, `StatementNotions.SegalTricategory.rightTri`: the
  triangles of the unitors.
* `StatementNotions.SegalTricategory.lNat_triangleComm`,
  `StatementNotions.SegalTricategory.rNat_triangleComm`: their naturality cells.
* `StatementNotions.SegalTricategory.assoc_triangleComm`,
  `StatementNotions.SegalTricategory.left_triangleComm`,
  `StatementNotions.SegalTricategory.right_triangleComm`: the comparisons of the string.
-/

universe w v u u₀ w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃

noncomputable section

open CategoryTheory Bicategory AlgebraicTricategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace StatementNotions.SegalTricategory

section Transformation

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {C : Type u₂} [Bicategory.{w₂, v₂} C]

/-- The triangle of a transformation at an identity is the given one. -/
theorem conjTri_appTri_id {T T' : A ⥤ᵖ C} (θ : Pseudofunctor.StrongTrans T T') {o : A} {z : C}
    {p : T.obj o ⟶ z} {q : T'.obj o ⟶ z} (ω : θ.app o ≫ q ≅ p) {i : T.map (𝟙 o) ≫ p ≅ p}
    {j : T'.map (𝟙 o) ≫ q ≅ q} (hi : TriangleComm i (λ_ p) (T.mapId o).hom)
    (hj : TriangleComm j (λ_ q) (T'.mapId o).hom) : conjTri (θ.appTri ω (𝟙 o)) i j = ω := by
  obtain rfl : whiskerRightIso (T.mapId o) p ≪≫ λ_ p = i := Iso.ext hi
  obtain rfl : whiskerRightIso (T'.mapId o) q ≪≫ λ_ q = j := Iso.ext hj
  ext
  simp only [Pseudofunctor.StrongTrans.appTri, conjTri, θ.naturality_id_iso, Iso.trans_hom,
    Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Category.assoc]
  rw [whisker_exchange_assoc]
  simp

/-- The identity pseudofunctor maps a triangle to itself. -/
theorem conjTri_mapTri_id {a b o : A} {x : a ⟶ o} {y : b ⟶ o} {u : a ⟶ b} (n : u ≫ y ≅ x) :
    conjTri ((Pseudofunctor.id A).mapTri n (𝟙 o)) (ρ_ x) (ρ_ y) = n := by
  ext
  change u ◁ (ρ_ y).inv ≫ ((α_ u y (𝟙 _)).inv ≫ (𝟙 _ ≫ n.hom) ▷ 𝟙 _) ≫ (ρ_ x).hom = n.hom
  simp

/-- The comparison of identities of the identity pseudofunctor lies over an object. -/
theorem id_mapId_triangleComm (o : A) :
    TriangleComm (ρ_ (𝟙 o)) (λ_ (𝟙 o)) ((Pseudofunctor.id A).mapId o).hom := by
  change 𝟙 (𝟙 o) ▷ 𝟙 o ≫ (λ_ (𝟙 o)).hom = (ρ_ (𝟙 o)).hom
  simp [unitors_equal]

/-- A 2-cell between a composite of triangles and a triangle lies over `z` for isomorphic ends. -/
theorem comp_conjTri_trans {a b c z : A} {x x' : a ⟶ z} {y y' : b ⟶ z} {k : c ⟶ z} {u : a ⟶ b}
    {v : b ⟶ c} {u' : a ⟶ c} {n : u ≫ y ≅ x} {m : v ≫ k ≅ y} {n' : u' ≫ k ≅ x} {t : u ≫ v ⟶ u'}
    (h : TriangleComm (compTri n m) n' t) (i : x ≅ x') (j : y ≅ y') :
    TriangleComm (compTri (conjTri n i j) (m ≪≫ j)) (n' ≪≫ i) t := by
  unfold TriangleComm at *
  simp [reassoc_of% h, compTri, conjTri]

/-- The triangle of the image of an identity. -/
def idTri (T : A ⥤ᵖ C) {o : A} {z : C} (p : T.obj o ⟶ z) : p ≫ 𝟙 z ≅ T.map (𝟙 o) ≫ p :=
  ρ_ p ≪≫ (λ_ p).symm ≪≫ whiskerRightIso (T.mapId o).symm p

/-- A composite of triangles of images of identities. -/
theorem compTri_mapTri_idTri {E : Type u₃} [Bicategory.{w₃, v₃} E] (S : A ⥤ᵖ C) (T : C ⥤ᵖ E)
    {o : A} {o' : C} {k x : S.obj o ⟶ o'} (i : S.map (𝟙 o) ≫ k ≅ x) {z : E} (p : T.obj o' ⟶ z) :
    compTri (T.mapTri (idTri S k ≪≫ i) p) (idTri T p) =
      idTri (S.comp T) (T.map k ≫ p) ≪≫ T.mapTri i p := by
  ext
  have h : T.map k ◁ (T.mapId o').inv ≫ (T.mapComp k (𝟙 o')).inv ≫ T.map₂ (ρ_ k).hom =
      (ρ_ (T.map k)).hom := by simp [T.map₂_right_unitor]
  have h' : T.map₂ (λ_ k).inv ≫ T.map₂ ((S.mapId o).inv ▷ k) =
      (λ_ (T.map k)).inv ≫ (T.mapId _).inv ▷ T.map k ≫ T.map₂ (S.mapId o).inv ▷ T.map k ≫
        (T.mapComp _ _).inv := by
    rw [T.map₂_whisker_right, T.mapComp_id_left_hom, Category.assoc, Category.assoc,
      T.map₂_inv_hom_assoc]
  calc
    _ = 𝟙 _ ⊗≫ (T.map k ◁ (T.mapId o').inv ≫ (T.mapComp k (𝟙 o')).inv ≫ T.map₂ (ρ_ k).hom) ▷ p ⊗≫
          (T.map₂ (λ_ k).inv ≫ T.map₂ ((S.mapId o).inv ▷ k)) ▷ p ≫ T.map₂ i.hom ▷ p := by
      simp only [compTri, Pseudofunctor.mapTri, idTri, Iso.trans_hom, Iso.symm_hom,
        whiskerRightIso_hom, whiskerLeftIso_hom, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂_comp]
      bicategory
    _ = ((ρ_ _).hom ≫ (λ_ _).inv ≫ ((T.mapId _).inv ≫ T.map₂ (S.mapId o).inv) ▷ (T.map k ≫ p)) ≫
          (α_ _ _ _).inv ≫ ((T.mapComp _ _).inv ≫ T.map₂ i.hom) ▷ p := by
      rw [h, h']
      bicategory

/-- A transformation at an identity. -/
theorem appTri_id_triangleComm {T T' : A ⥤ᵖ C} (θ : Pseudofunctor.StrongTrans T T') {o : A} {z : C}
    {p : T.obj o ⟶ z} {q : T'.obj o ⟶ z} (ω : θ.app o ≫ q ≅ p) :
    TriangleComm (compTri (θ.appTri ω (𝟙 o)) (idTri T' q)) (idTri T p) ω.hom := by
  have h : θ.app o ◁ (T'.mapId o).inv ≫ (θ.naturality (𝟙 o)).inv =
      (ρ_ (θ.app o)).hom ≫ (λ_ (θ.app o)).inv ≫ (T.mapId o).inv ▷ θ.app o := by
    rw [← cancel_mono (θ.naturality (𝟙 o)).hom, ← cancel_mono (θ.app o ◁ (T'.mapId o).hom)]
    simp [θ.naturality_id o]
  simp only [TriangleComm, compTri, Pseudofunctor.StrongTrans.appTri, idTri, Iso.trans_hom,
    Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
  calc
    _ = 𝟙 _ ⊗≫ (𝟙 (T.obj o) ◁ ω.hom ≫ (T.mapId o).inv ▷ p) := by bicategory
    _ = 𝟙 _ ⊗≫ (θ.app o ◁ (T'.mapId o).inv ≫ (θ.naturality (𝟙 o)).inv) ▷ q ⊗≫
          T.map (𝟙 o) ◁ ω.hom := by
      rw [whisker_exchange, h]
      bicategory
    _ = _ := by bicategory

end Transformation

variable {Obj : Type u₀} {Hom : Obj → Obj → Type u} [∀ a b, Bicategory.{w, v} (Hom a b)]
  {comp : ∀ a b c : Obj, Hom a b × Hom b c ⥤ᵖ Hom a c}
  {id : ∀ a : Obj, LocallyDiscrete (Discrete PUnit.{1}) ⥤ᵖ Hom a a}

/-- The triangle of the identity of an identity. -/
def unitTri {a : Obj} {i : Hom a a} (ι : idObj id a ⟶ i) : idHom id a ≫ ι ≅ ι :=
  whiskerRightIso ((id a).mapId pt) ι ≪≫ λ_ ι

/-- The triangle of a comparison of composites. -/
def compositeTri {a b c : Obj} {f : Hom a b} {g : Hom b c} {h : Hom a c}
    (χ : compObj comp f g ⟶ h) : χ ≫ 𝟙 h ≅ compHom comp (𝟙 f) (𝟙 g) ≫ χ :=
  ρ_ χ ≪≫ (λ_ χ).symm ≪≫ whiskerRightIso (compIdIso comp f g).symm χ

theorem unitTri_hom {a : Obj} {i : Hom a a} (ι : idObj id a ⟶ i) :
    (unitTri ι).hom = idHom id a ◁ (unitTri ι).inv ≫ (α_ _ _ _).inv ≫
      (((id a).mapComp (𝟙 pt) (𝟙 pt)).inv ≫ (id a).map₂ (ρ_ (𝟙 pt)).hom) ▷ ι ≫
        (unitTri ι).hom := by
  rw [(id a).map₂_right_unitor]
  simp [unitTri]

/-- The triangle of a composite with identities. -/
theorem compTri_compositeTri {a b c : Obj} {f : Hom a b} {g : Hom b c} {h : Hom a c}
    (χ : compObj comp f g ⟶ h) {A : Hom a b} {B : Hom b c} (x : A ⟶ f) (y : B ⟶ g) :
    compTri (tensorTri χ (ρ_ x) (ρ_ y)) (compositeTri χ) = ρ_ (compHom comp x y ≫ χ) := by
  ext
  change (α_ _ _ _).hom ≫ compHom comp x y ◁ ((ρ_ χ).hom ≫ (λ_ χ).inv ≫
    ((comp a b c).mapId (f, g)).inv ▷ χ) ≫ (α_ _ _ _).inv ≫
      (((comp a b c).mapComp (x ×ₘ y) (𝟙 (f, g))).inv ≫ (comp a b c).map₂ (ρ_ (x ×ₘ y)).hom) ▷ χ =
        (ρ_ (compHom comp x y ≫ χ)).hom
  rw [(comp a b c).map₂_right_unitor]
  simp

section Left

variable (leftUnitor : ∀ a b : Obj,
    Bicategory.Equivalence (idComp comp id a b) (Pseudofunctor.id (Hom a b)))
  {a b : Obj} {i : Hom a a} {f : Hom a b} {ι : idObj id a ⟶ i} {χ : compObj comp i f ⟶ f}
  (γ : compHom comp ι (𝟙 f) ≫ χ ≅ lApp leftUnitor f)

/-- The triangle of the left unitor. -/
def leftTri {A : Hom a b} (x : A ⟶ f) : lApp leftUnitor A ≫ x ≅ compHom comp ι x ≫ χ :=
  conjTri ((leftUnitor a b).hom.appTri (o := f) (z := f) (p := compHom comp ι (𝟙 f) ≫ χ)
    (q := 𝟙 f) (ρ_ _ ≪≫ γ.symm) (a := A) x) (tensorTri χ (unitTri ι) (ρ_ x)) (ρ_ x)

variable (ι χ) in
theorem tensorTri_unit_left {A A' : Hom a b} {x : A ⟶ f} {x' : A' ⟶ f} {u : A ⟶ A'}
    (n : u ≫ x' ≅ x) :
    tensorTri χ (unitTri ι) n =
      conjTri ((idComp comp id a b).mapTri n (compHom comp ι (𝟙 f) ≫ χ))
        (tensorTri χ (unitTri ι) (ρ_ x)) (tensorTri χ (unitTri ι) (ρ_ x')) := by
  refine Eq.trans ?_ (congrArg (fun i => conjTri i _ _)
    ((Pseudofunctor.mapTri_comp (Bicategory.Prod.sectR pt (Hom a b)).toPseudofunctor
      ((prodMap (id a) (Pseudofunctor.id (Hom a b))).comp (comp a a b)) n _).trans
    (Pseudofunctor.mapTri_comp (prodMap (id a) (Pseudofunctor.id (Hom a b))) (comp a a b)
      (a := (pt, A)) (b := (pt, A')) (o := (pt, f)) (x := 𝟙 pt ×ₘ x) (y := 𝟙 pt ×ₘ x')
      (u := 𝟙 pt ×ₘ u) _ _)).symm)
  refine Eq.trans ?_ ((comp a a b).mapTri_whisker (a := (idObj id a, A)) (b := (idObj id a, A'))
    (o := (idObj id a, f)) (o' := (i, f)) (x := idHom id a ×ₘ x) (y := idHom id a ×ₘ x')
    (u := idHom id a ×ₘ u) (k := (ι ×ₘ 𝟙 f)) _ (Iso.prod (unitTri ι) (ρ_ x))
    (Iso.prod (unitTri ι) (ρ_ x')) χ)
  refine congrArg (fun i => (comp a a b).mapTri i χ) (Iso.ext (Prod.ext (unitTri_hom ι) ?_))
  change n.hom = u ◁ (ρ_ x').inv ≫ (α_ u x' (𝟙 _)).inv ≫ (𝟙 _ ≫ 𝟙 _ ≫ n.hom) ▷ 𝟙 _ ≫ (ρ_ x).hom
  simp

/-- The naturality cells of the left unitor lie over a string. -/
theorem lNat_triangleComm {A A' : Hom a b} {x : A ⟶ f} {x' : A' ⟶ f} {u : A ⟶ A'}
    (n : u ≫ x' ≅ x) :
    TriangleComm (compTri (tensorTri χ (unitTri ι) n) (leftTri leftUnitor γ x'))
      (compTri (leftTri leftUnitor γ x) n) (lNat leftUnitor u).hom := by
  have h := ((leftUnitor a b).hom.naturality_triangleComm (o := f) (z := f)
    (p := compHom comp ι (𝟙 f) ≫ χ) (q := 𝟙 f) (ρ_ _ ≪≫ γ.symm) n).comp_conjTri
      (tensorTri χ (unitTri ι) (ρ_ x)) (tensorTri χ (unitTri ι) (ρ_ x')) (ρ_ x) (ρ_ x')
  rwa [← tensorTri_unit_left, conjTri_mapTri_id] at h

variable (ι χ) in
theorem idComp_mapId_triangleComm : TriangleComm (tensorTri χ (unitTri ι) (ρ_ (𝟙 f)))
    (λ_ (compHom comp ι (𝟙 f) ≫ χ)) ((idComp comp id a b).mapId f).hom := by
  have h : ((idComp comp id a b).mapId f).hom =
      (comp a a b).map₂ (((id a).mapId pt).hom ×ₘ 𝟙 (𝟙 f)) ≫ (compIdIso comp _ _).hom := by
    change (comp a a b).map₂ ((prodMap (id a) (Pseudofunctor.id (Hom a b))).map₂ (𝟙 (𝟙 (pt, f)))) ≫
      (comp a a b).map₂ ((prodMap (id a) (Pseudofunctor.id (Hom a b))).mapId (pt, f)).hom ≫
        (compIdIso comp _ _).hom = _
    rw [PrelaxFunctor.map₂_id, PrelaxFunctor.map₂_id, Category.id_comp]
    rfl
  rw [h, ← (Iso.ext unitors_equal : λ_ (𝟙 f) = ρ_ (𝟙 f))]
  exact (map₂_triangleComm χ (by rfl) (.refl _)).comp (compIdIso_triangleComm χ ι (𝟙 f))

/-- The comparison with the left unitor lies over a string. -/
theorem left_triangleComm :
    TriangleComm (compTri (tensorTri χ (ρ_ ι) (λ_ (𝟙 f))) (compositeTri χ))
      (leftTri leftUnitor γ (𝟙 f)) γ.hom := by
  have h : leftTri leftUnitor γ (𝟙 f) = ρ_ _ ≪≫ γ.symm := conjTri_appTri_id (leftUnitor a b).hom
    (o := f) _ (idComp_mapId_triangleComm ι χ) (id_mapId_triangleComm f)
  rw [h, (Iso.ext unitors_equal : λ_ (𝟙 f) = ρ_ (𝟙 f)), compTri_compositeTri]
  simp [TriangleComm]

end Left

section Right

variable (rightUnitor : ∀ a b : Obj,
    Bicategory.Equivalence (compId comp id a b) (Pseudofunctor.id (Hom a b)))
  {a b : Obj} {i : Hom b b} {f : Hom a b} {ι : idObj id b ⟶ i} {χ : compObj comp f i ⟶ f}
  (δ : compHom comp (𝟙 f) ι ≫ χ ≅ rApp rightUnitor f)

/-- The triangle of the right unitor. -/
def rightTri {A : Hom a b} (x : A ⟶ f) : rApp rightUnitor A ≫ x ≅ compHom comp x ι ≫ χ :=
  conjTri ((rightUnitor a b).hom.appTri (o := f) (z := f) (p := compHom comp (𝟙 f) ι ≫ χ)
    (q := 𝟙 f) (ρ_ _ ≪≫ δ.symm) (a := A) x) (tensorTri χ (ρ_ x) (unitTri ι)) (ρ_ x)

variable (ι χ) in
theorem tensorTri_unit_right {A A' : Hom a b} {x : A ⟶ f} {x' : A' ⟶ f} {u : A ⟶ A'}
    (n : u ≫ x' ≅ x) :
    tensorTri χ n (unitTri ι) =
      conjTri ((compId comp id a b).mapTri n (compHom comp (𝟙 f) ι ≫ χ))
        (tensorTri χ (ρ_ x) (unitTri ι)) (tensorTri χ (ρ_ x') (unitTri ι)) := by
  refine Eq.trans ?_ (congrArg (fun i => conjTri i _ _)
    ((Pseudofunctor.mapTri_comp (Bicategory.Prod.sectL (Hom a b) pt).toPseudofunctor
      ((prodMap (Pseudofunctor.id (Hom a b)) (id b)).comp (comp a b b)) n _).trans
    (Pseudofunctor.mapTri_comp (prodMap (Pseudofunctor.id (Hom a b)) (id b)) (comp a b b)
      (a := (A, pt)) (b := (A', pt)) (o := (f, pt)) (x := x ×ₘ 𝟙 pt) (y := x' ×ₘ 𝟙 pt)
      (u := u ×ₘ 𝟙 pt) _ _)).symm)
  refine Eq.trans ?_ ((comp a b b).mapTri_whisker (a := (A, idObj id b)) (b := (A', idObj id b))
    (o := (f, idObj id b)) (o' := (f, i)) (x := x ×ₘ idHom id b) (y := x' ×ₘ idHom id b)
    (u := u ×ₘ idHom id b) (k := (𝟙 f ×ₘ ι)) _ (Iso.prod (ρ_ x) (unitTri ι))
    (Iso.prod (ρ_ x') (unitTri ι)) χ)
  refine congrArg (fun i => (comp a b b).mapTri i χ) (Iso.ext (Prod.ext ?_ (unitTri_hom ι)))
  change n.hom = u ◁ (ρ_ x').inv ≫ (α_ u x' (𝟙 _)).inv ≫ (𝟙 _ ≫ 𝟙 _ ≫ n.hom) ▷ 𝟙 _ ≫ (ρ_ x).hom
  simp

/-- The naturality cells of the right unitor lie over a string. -/
theorem rNat_triangleComm {A A' : Hom a b} {x : A ⟶ f} {x' : A' ⟶ f} {u : A ⟶ A'}
    (n : u ≫ x' ≅ x) :
    TriangleComm (compTri (tensorTri χ n (unitTri ι)) (rightTri rightUnitor δ x'))
      (compTri (rightTri rightUnitor δ x) n) (rNat rightUnitor u).hom := by
  have h := ((rightUnitor a b).hom.naturality_triangleComm (o := f) (z := f)
    (p := compHom comp (𝟙 f) ι ≫ χ) (q := 𝟙 f) (ρ_ _ ≪≫ δ.symm) n).comp_conjTri
      (tensorTri χ (ρ_ x) (unitTri ι)) (tensorTri χ (ρ_ x') (unitTri ι)) (ρ_ x) (ρ_ x')
  rwa [← tensorTri_unit_right, conjTri_mapTri_id] at h

variable (ι χ) in
theorem compId_mapId_triangleComm : TriangleComm (tensorTri χ (ρ_ (𝟙 f)) (unitTri ι))
    (λ_ (compHom comp (𝟙 f) ι ≫ χ)) ((compId comp id a b).mapId f).hom := by
  have h : ((compId comp id a b).mapId f).hom =
      (comp a b b).map₂ (𝟙 (𝟙 f) ×ₘ ((id b).mapId pt).hom) ≫ (compIdIso comp _ _).hom := by
    change (comp a b b).map₂ ((prodMap (Pseudofunctor.id (Hom a b)) (id b)).map₂ (𝟙 (𝟙 (f, pt)))) ≫
      (comp a b b).map₂ ((prodMap (Pseudofunctor.id (Hom a b)) (id b)).mapId (f, pt)).hom ≫
        (compIdIso comp _ _).hom = _
    rw [PrelaxFunctor.map₂_id, PrelaxFunctor.map₂_id, Category.id_comp]
    rfl
  rw [h, ← (Iso.ext unitors_equal : λ_ (𝟙 f) = ρ_ (𝟙 f))]
  exact (map₂_triangleComm χ (.refl _) (by rfl)).comp (compIdIso_triangleComm χ (𝟙 f) ι)

/-- The comparison with the right unitor lies over a string. -/
theorem right_triangleComm :
    TriangleComm (compTri (tensorTri χ (λ_ (𝟙 f)) (ρ_ ι)) (compositeTri χ))
      (rightTri rightUnitor δ (𝟙 f)) δ.hom := by
  have h : rightTri rightUnitor δ (𝟙 f) = ρ_ _ ≪≫ δ.symm := conjTri_appTri_id (rightUnitor a b).hom
    (o := f) _ (compId_mapId_triangleComm ι χ) (id_mapId_triangleComm f)
  rw [h, (Iso.ext unitors_equal : λ_ (𝟙 f) = ρ_ (𝟙 f)), compTri_compositeTri]
  simp [TriangleComm]

end Right

section Associator

variable (associator : ∀ a b c d : Obj,
    Bicategory.Equivalence (assocSource comp a b c d) (assocTarget comp a b c d))
  {a b c d : Obj} {f₀₁ : Hom a b} {f₁₂ : Hom b c} {f₂₃ : Hom c d} {f₀₂ : Hom a c} {f₁₃ : Hom b d}
  {f₀₃ : Hom a d} {χ₀₁₂ : compObj comp f₀₁ f₁₂ ⟶ f₀₂} {χ₀₂₃ : compObj comp f₀₂ f₂₃ ⟶ f₀₃}
  {χ₁₂₃ : compObj comp f₁₂ f₂₃ ⟶ f₁₃} {χ₀₁₃ : compObj comp f₀₁ f₁₃ ⟶ f₀₃}

variable (χ₀₁₂ χ₀₂₃) in
/-- The triangle of the comparison of the composites `(f₀₁ ⊗ f₁₂) ⊗ f₂₃`. -/
theorem compositeTri_left :
    compTri (tensorTri χ₀₂₃ (compositeTri χ₀₁₂) (λ_ (𝟙 f₂₃))) (compositeTri χ₀₂₃) =
      idTri (assocSource comp a b c d) (o := ((f₀₁, f₁₂), f₂₃))
        (compHom comp χ₀₁₂ (𝟙 f₂₃) ≫ χ₀₂₃) ≪≫
        tensorTri χ₀₂₃ (Iso.refl (compHom comp (𝟙 f₀₁) (𝟙 f₁₂) ≫ χ₀₁₂)) (ρ_ (𝟙 f₂₃)) := by
  refine Eq.trans ?_ (compTri_mapTri_idTri
    (prodMap (comp a b c) (Pseudofunctor.id (Hom c d))) (comp a c d) (o := ((f₀₁, f₁₂), f₂₃))
    (o' := (f₀₂, f₂₃)) (k := (χ₀₁₂ ×ₘ 𝟙 f₂₃))
    (Iso.prod (Iso.refl (compHom comp (𝟙 f₀₁) (𝟙 f₁₂) ≫ χ₀₁₂)) (ρ_ (𝟙 f₂₃))) χ₀₂₃)
  refine congrArg (fun i => compTri ((comp a c d).mapTri i χ₀₂₃) (compositeTri χ₀₂₃))
    (Iso.ext (Prod.ext ?_ ?_))
  · change (compositeTri χ₀₁₂).hom = (compositeTri χ₀₁₂).hom ≫ 𝟙 _
    simp
  · change (λ_ (𝟙 f₂₃)).hom = ((ρ_ (𝟙 f₂₃)).hom ≫ (λ_ (𝟙 f₂₃)).inv ≫ 𝟙 (𝟙 f₂₃) ▷ 𝟙 f₂₃) ≫
      (ρ_ (𝟙 f₂₃)).hom
    simp [unitors_equal]

variable (χ₁₂₃ χ₀₁₃) in
/-- The triangle of the comparison of the composites `f₀₁ ⊗ (f₁₂ ⊗ f₂₃)`. -/
theorem compositeTri_right :
    compTri (tensorTri χ₀₁₃ (λ_ (𝟙 f₀₁)) (compositeTri χ₁₂₃)) (compositeTri χ₀₁₃) =
      idTri (assocTarget comp a b c d) (o := ((f₀₁, f₁₂), f₂₃))
        (compHom comp (𝟙 f₀₁) χ₁₂₃ ≫ χ₀₁₃) ≪≫
        tensorTri χ₀₁₃ (ρ_ (𝟙 f₀₁)) (Iso.refl (compHom comp (𝟙 f₁₂) (𝟙 f₂₃) ≫ χ₁₂₃)) := by
  refine Eq.trans ?_ ((compTri_mapTri_idTri
    (prodMap (Pseudofunctor.id (Hom a b)) (comp b c d)) (comp a b d) (o := (f₀₁, (f₁₂, f₂₃)))
    (o' := (f₀₁, f₁₃)) (k := (𝟙 f₀₁ ×ₘ χ₁₂₃))
    (Iso.prod (ρ_ (𝟙 f₀₁)) (Iso.refl (compHom comp (𝟙 f₁₂) (𝟙 f₂₃) ≫ χ₁₂₃))) χ₀₁₃).trans ?_)
  · refine congrArg (fun i => compTri ((comp a b d).mapTri i χ₀₁₃) (compositeTri χ₀₁₃))
      (Iso.ext (Prod.ext ?_ ?_))
    · change (λ_ (𝟙 f₀₁)).hom = ((ρ_ (𝟙 f₀₁)).hom ≫ (λ_ (𝟙 f₀₁)).inv ≫ 𝟙 (𝟙 f₀₁) ▷ 𝟙 f₀₁) ≫
        (ρ_ (𝟙 f₀₁)).hom
      simp [unitors_equal]
    · change (compositeTri χ₁₂₃).hom = (compositeTri χ₁₂₃).hom ≫ 𝟙 _
      simp
  · refine congrArg (· ≪≫ _) (Iso.ext ?_)
    let R := (prodMap (Pseudofunctor.id (Hom a b)) (comp b c d)).comp (comp a b d)
    change _ = (ρ_ _).hom ≫ (λ_ _).inv ≫ ((R.mapId (f₀₁, (f₁₂, f₂₃))).inv ≫ R.map₂ (𝟙 _)) ▷ _
    rw [R.map₂_id, Category.comp_id]
    rfl

/-- The comparison with the associator lies over a string. -/
theorem assoc_triangleComm
    (ω : assocApp associator f₀₁ f₁₂ f₂₃ ≫ compHom comp (𝟙 f₀₁) χ₁₂₃ ≫ χ₀₁₃ ≅
      compHom comp χ₀₁₂ (𝟙 f₂₃) ≫ χ₀₂₃) :
    TriangleComm
      (compTri (assocTri associator ω (𝟙 f₀₁) (𝟙 f₁₂) (𝟙 f₂₃))
        (compTri (tensorTri χ₀₁₃ (λ_ (𝟙 f₀₁)) (compositeTri χ₁₂₃)) (compositeTri χ₀₁₃)))
      (compTri (tensorTri χ₀₂₃ (compositeTri χ₀₁₂) (λ_ (𝟙 f₂₃))) (compositeTri χ₀₂₃)) ω.hom := by
  rw [compositeTri_left, compositeTri_right]
  exact comp_conjTri_trans (appTri_id_triangleComm (associator a b c d).hom
    (o := ((f₀₁, f₁₂), f₂₃)) ω) _ _

end Associator

end StatementNotions.SegalTricategory
