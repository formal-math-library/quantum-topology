import Canon.Models.CondensationRelComp

universe w v u

namespace KarCondensation

open CategoryTheory Bicategory Idempotents

variable {B : Type u} [Bicategory.{w, v} B]

namespace CondBimod

/-- Over `star a` on the left, the left action of a bimodule, read through the unitor, is
idempotent. The right side `Q` is arbitrary. -/
theorem starActL_idem {a : B} {Q : KarObj B} (M : CondBimod (star a) Q) :
    ((λ_ M.X).inv ≫ M.actL) ≫ ((λ_ M.X).inv ≫ M.actL) = (λ_ M.X).inv ≫ M.actL := by
  have h' : 𝟙 a ◁ M.actL ≫ M.actL =
      (α_ (𝟙 a) (star a).e M.X).inv ≫ (λ_ (𝟙 a)).hom ▷ M.X ≫ M.actL := by
    rw [M.mul_actL, Iso.inv_hom_id_assoc]
  rw [Category.assoc, leftUnitor_inv_naturality_assoc, h']
  bicategory

/-- Over `star b` on the right, the right action of a bimodule, read through the unitor, is
idempotent. The left side `P` is arbitrary. -/
theorem starActR_idem {b : B} {P : KarObj B} (M : CondBimod P (star b)) :
    ((ρ_ M.X).inv ≫ M.actR) ≫ ((ρ_ M.X).inv ≫ M.actR) = (ρ_ M.X).inv ≫ M.actR := by
  have h' : M.actR ▷ 𝟙 b ≫ M.actR =
      (α_ M.X (star b).e (𝟙 b)).hom ≫ M.X ◁ (λ_ (𝟙 b)).hom ≫ M.actR := by
    rw [M.actR_mul, Iso.hom_inv_id_assoc]
  rw [Category.assoc, rightUnitor_inv_naturality_assoc, h']
  bicategory

/-- Over `star a` on the left, the left action and coaction are the left unitor and its inverse,
whatever the right side: `(λ_ X).inv ≫ actL = 𝟙` and `coactL ≫ (λ_ X).hom = 𝟙`. -/
theorem forcedLeft_of_star {a : B} {Q : KarObj B} (M : CondBimod (star a) Q) :
    (λ_ M.X).inv ≫ M.actL = 𝟙 M.X ∧ M.coactL ≫ (λ_ M.X).hom = 𝟙 M.X := by
  have hs : (M.coactL ≫ (λ_ M.X).hom) ≫ ((λ_ M.X).inv ≫ M.actL) = 𝟙 M.X := by
    rw [Category.assoc, Iso.hom_inv_id_assoc, M.coactL_actL]
  have ha := eq_id_of_idem_of_retraction (starActL_idem M) hs
  rw [ha, Category.comp_id] at hs
  exact ⟨ha, hs⟩

/-- Over `star b` on the right, the right action and coaction are the right unitor and its
inverse, whatever the left side: `(ρ_ X).inv ≫ actR = 𝟙` and `coactR ≫ (ρ_ X).hom = 𝟙`. -/
theorem forcedRight_of_star {b : B} {P : KarObj B} (M : CondBimod P (star b)) :
    (ρ_ M.X).inv ≫ M.actR = 𝟙 M.X ∧ M.coactR ≫ (ρ_ M.X).hom = 𝟙 M.X := by
  have hs : (M.coactR ≫ (ρ_ M.X).hom) ≫ ((ρ_ M.X).inv ≫ M.actR) = 𝟙 M.X := by
    rw [Category.assoc, Iso.hom_inv_id_assoc, M.coactR_actR]
  have ha := eq_id_of_idem_of_retraction (starActR_idem M) hs
  rw [ha, Category.comp_id] at hs
  exact ⟨ha, hs⟩

/-- Over `star a` on the left, the left action of a bimodule is the left unitor. -/
theorem actL_eq_of_star {a : B} {Q : KarObj B} (M : CondBimod (star a) Q) :
    M.actL = (λ_ M.X).hom := by
  rw [← Category.comp_id (λ_ M.X).hom, ← Iso.inv_comp_eq]
  exact (forcedLeft_of_star M).1

/-- Over `star a` on the left, the left coaction of a bimodule is the inverse left unitor. -/
theorem coactL_eq_of_star {a : B} {Q : KarObj B} (M : CondBimod (star a) Q) :
    M.coactL = (λ_ M.X).inv :=
  (Iso.comp_hom_eq_id _).1 (forcedLeft_of_star M).2

/-- Over `star b` on the right, the right action of a bimodule is the right unitor. -/
theorem actR_eq_of_star {b : B} {P : KarObj B} (M : CondBimod P (star b)) :
    M.actR = (ρ_ M.X).hom := by
  rw [← Category.comp_id (ρ_ M.X).hom, ← Iso.inv_comp_eq]
  exact (forcedRight_of_star M).1

/-- Over `star b` on the right, the right coaction of a bimodule is the inverse right unitor. -/
theorem coactR_eq_of_star {b : B} {P : KarObj B} (M : CondBimod P (star b)) :
    M.coactR = (ρ_ M.X).inv :=
  (Iso.comp_hom_eq_id _).1 (forcedRight_of_star M).2

/-- The relative idempotent through a base point is the identity: for `M : P → star b` and
`N : star b → R`, `relIdem M N = 𝟙 (M.X ≫ N.X)`. -/
theorem relIdem_star {b : B} {P R : KarObj B} (M : CondBimod P (star b))
    (N : CondBimod (star b) R) : relIdem M N = 𝟙 (M.X ≫ N.X) := by
  unfold relIdem
  rw [coactR_eq_of_star M, actL_eq_of_star N]
  bicategory

variable [HomSplitting B]

/-- Through a base point, projection then inclusion of the composite is the identity. -/
@[reassoc]
theorem compπ_compι_star {b : B} {P R : KarObj B} (M : CondBimod P (star b))
    (N : CondBimod (star b) R) : compπ M N ≫ compι M N = 𝟙 (M.X ≫ N.X) := by
  rw [compπ_compι, relIdem_star]

/-- Through a base point, `Z ◁ compπ M N ≫ Z ◁ compι M N` is the identity (stated with a
trailing 2-morphism `h`, for rewriting). -/
theorem whiskerLeft_compπ_compι_star {b : B} {P R : KarObj B} (M : CondBimod P (star b))
    (N : CondBimod (star b) R) {z : B} (Z : z ⟶ P.obj) {Y : z ⟶ R.obj} (h : Z ≫ M.X ≫ N.X ⟶ Y) :
    Z ◁ compπ M N ≫ Z ◁ compι M N ≫ h = h := by
  rw [← whiskerLeft_comp_assoc, compπ_compι_star, whiskerLeft_id, Category.id_comp]

/-- Through a base point, `compπ M N ▷ Z ≫ compι M N ▷ Z` is the identity (stated with a
trailing 2-morphism `h`, for rewriting). -/
theorem compπ_compι_star_whiskerRight {b : B} {P R : KarObj B} (M : CondBimod P (star b))
    (N : CondBimod (star b) R) {z : B} (Z : R.obj ⟶ z) {Y : P.obj ⟶ z}
    (h : (M.X ≫ N.X) ≫ Z ⟶ Y) : compπ M N ▷ Z ≫ compι M N ▷ Z ≫ h = h := by
  rw [← comp_whiskerRight_assoc, compπ_compι_star, id_whiskerRight, Category.id_comp]

/-- Through a base point, the composite `compX M N` is isomorphic to `M.X ≫ N.X` by the
projection, with the inclusion as inverse. -/
@[simps]
noncomputable def compStarIso {b : B} {P R : KarObj B} (M : CondBimod P (star b))
    (N : CondBimod (star b) R) : M.X ≫ N.X ≅ compX M N where
  hom := compπ M N
  inv := compι M N
  hom_inv_id := compπ_compι_star M N
  inv_hom_id := compι_compπ M N

end CondBimod

open CondBimod

/-- The functor `CondBimod (star a) (star b) ⥤ (a ⟶ b)` forgetting the actions and coactions. -/
def starForget (a b : B) : CondBimod (star a) (star b) ⥤ (a ⟶ b) where
  obj M := M.X
  map f := f.hom

/-- The functor `(a ⟶ b) ⥤ CondBimod (star a) (star b)` sending `c` to `ofHom c`. -/
def ofHomFunctor (a b : B) : (a ⟶ b) ⥤ CondBimod (star a) (star b) where
  obj := ofHom
  map := ofHomMap
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Every bimodule `M : star a → star b` is isomorphic to `ofHom M.X`, by the identity of
`M.X`: its actions and coactions are forced to be the unitors. -/
def isoOfHom {a b : B} (M : CondBimod (star a) (star b)) : M ≅ ofHom M.X where
  hom :=
    { hom := 𝟙 M.X
      actL := by
        change M.actL ≫ 𝟙 M.X = 𝟙 a ◁ 𝟙 M.X ≫ (λ_ M.X).hom
        rw [Category.comp_id, whiskerLeft_id, Category.id_comp, actL_eq_of_star]
      actR := by
        change M.actR ≫ 𝟙 M.X = 𝟙 M.X ▷ 𝟙 b ≫ (ρ_ M.X).hom
        rw [Category.comp_id, id_whiskerRight, Category.id_comp, actR_eq_of_star] }
  inv :=
    { hom := 𝟙 M.X
      actL := by
        change (λ_ M.X).hom ≫ 𝟙 M.X = 𝟙 a ◁ 𝟙 M.X ≫ M.actL
        rw [Category.comp_id, whiskerLeft_id, Category.id_comp, actL_eq_of_star]
      actR := by
        change (ρ_ M.X).hom ≫ 𝟙 M.X = 𝟙 M.X ▷ 𝟙 b ≫ M.actR
        rw [Category.comp_id, id_whiskerRight, Category.id_comp, actR_eq_of_star] }
  hom_inv_id := hom_ext (Category.comp_id _)
  inv_hom_id := hom_ext (Category.comp_id _)

/-- The hom category `star a ⟶ star b` of `Kar(𝓑)` is equivalent to `a ⟶ b`: the functor
forgets to `X`, the inverse is `ofHom`. -/
def starHomEquiv (a b : B) : CondBimod (star a) (star b) ≌ (a ⟶ b) where
  functor := starForget a b
  inverse := ofHomFunctor a b
  unitIso := NatIso.ofComponents isoOfHom fun f =>
    hom_ext ((Category.comp_id f.hom).trans (Category.id_comp f.hom).symm)
  counitIso := NatIso.ofComponents (fun c => Iso.refl c) fun f =>
    (Category.comp_id f).trans (Category.id_comp f).symm
  functor_unitIso_comp _ := Category.comp_id _

/-- The functor of `starHomEquiv a b` sends a bimodule to its underlying 1-morphism. -/
theorem starHomEquiv_functor_obj {a b : B} (M : CondBimod (star a) (star b)) :
    (starHomEquiv a b).functor.obj M = M.X :=
  rfl

/-- The inverse of `starHomEquiv a b` sends a 1-morphism `c` to `ofHom c`. -/
theorem starHomEquiv_inverse_obj {a b : B} (c : a ⟶ b) :
    (starHomEquiv a b).inverse.obj c = ofHom c :=
  rfl

section StarComp

variable [HomSplitting B]

/-- Naturality of μ. The projection onto the composite is natural in the left bimodule:
`f ▷ N.X ≫ compπ M' N = compπ M N ≫ (f ▷ N)` for a 2-cell `f : M ⟶ M'`. -/
@[reassoc]
theorem compπ_naturality_left {P Q R : KarObj B} {M M' : CondBimod P Q} (f : M ⟶ M')
    (N : CondBimod Q R) :
    f.hom ▷ N.X ≫ compπ M' N = compπ M N ≫ (compWhiskerRight f N).hom := by
  change f.hom ▷ N.X ≫ compπ M' N = compπ M N ≫ compι M N ≫ f.hom ▷ N.X ≫ compπ M' N
  rw [← Category.assoc (compπ M N), compπ_compι, ← reassoc_of% relIdem_whiskerRight,
    relIdem_compπ]

/-- Naturality of μ. The projection onto the composite is natural in the right bimodule:
`M.X ◁ g ≫ compπ M N' = compπ M N ≫ (M ◁ g)` for a 2-cell `g : N ⟶ N'`. -/
@[reassoc]
theorem compπ_naturality_right {P Q R : KarObj B} (M : CondBimod P Q) {N N' : CondBimod Q R}
    (g : N ⟶ N') :
    M.X ◁ g.hom ≫ compπ M N' = compπ M N ≫ (compWhiskerLeft M g).hom := by
  change M.X ◁ g.hom ≫ compπ M N' = compπ M N ≫ compι M N ≫ M.X ◁ g.hom ≫ compπ M N'
  rw [← Category.assoc (compπ M N), compπ_compι, reassoc_of% relIdem_whiskerLeft,
    relIdem_compπ]

/-- Ε. The regular bimodule of `star a`, the identity 1-cell there, is `ofHom (𝟙 a)`. -/
def regularStarIso (a : B) : regular (star a) ≅ ofHom (𝟙 a) :=
  isoOfHom (regular (star a))

variable {a b c : B}

/-- Μ on bimodules. For bimodules between base points, the composite `comp M N` is
`ofHom (M.X ≫ N.X)`: the inclusion `compι M N` is an isomorphism of bimodules. -/
noncomputable def compStarBimodIso (M : CondBimod (star a) (star b))
    (N : CondBimod (star b) (star c)) : comp M N ≅ ofHom (M.X ≫ N.X) where
  hom :=
    { hom := compι M N
      actL := by
        change compActL M N ≫ compι M N = 𝟙 a ◁ compι M N ≫ (λ_ (M.X ≫ N.X)).hom
        unfold compActL
        rw [Category.assoc, Category.assoc, Category.assoc, compπ_compι_star, Category.comp_id,
          actL_eq_of_star M]
        bicategory
      actR := by
        change compActR M N ≫ compι M N = compι M N ▷ 𝟙 c ≫ (ρ_ (M.X ≫ N.X)).hom
        unfold compActR
        rw [Category.assoc, Category.assoc, Category.assoc, compπ_compι_star, Category.comp_id,
          actR_eq_of_star N]
        bicategory }
  inv :=
    { hom := compπ M N
      actL := by
        change (λ_ (M.X ≫ N.X)).hom ≫ compπ M N = 𝟙 a ◁ compπ M N ≫ compActL M N
        unfold compActL
        rw [← whiskerLeft_comp_assoc, compπ_compι_star, whiskerLeft_id, Category.id_comp,
          actL_eq_of_star M]
        bicategory
      actR := by
        change (ρ_ (M.X ≫ N.X)).hom ≫ compπ M N = compπ M N ▷ 𝟙 c ≫ compActR M N
        unfold compActR
        rw [← comp_whiskerRight_assoc, compπ_compι_star, id_whiskerRight, Category.id_comp,
          actR_eq_of_star N]
        bicategory }
  hom_inv_id := hom_ext (compι_compπ M N)
  inv_hom_id := hom_ext (compπ_compι_star M N)

/-- `compStarBimodIso` is natural in the left bimodule: it carries `f ▷ N` to `f ▷ N.X`. -/
theorem compStarBimodIso_naturality_left {M M' : CondBimod (star a) (star b)} (f : M ⟶ M')
    (N : CondBimod (star b) (star c)) :
    compWhiskerRight f N ≫ (compStarBimodIso M' N).hom =
      (compStarBimodIso M N).hom ≫ ofHomMap (f.hom ▷ N.X) := by
  apply hom_ext
  change (compι M N ≫ f.hom ▷ N.X ≫ compπ M' N) ≫ compι M' N = compι M N ≫ f.hom ▷ N.X
  rw [Category.assoc, Category.assoc, compπ_compι_star, Category.comp_id]

/-- `compStarBimodIso` is natural in the right bimodule: it carries `M ◁ g` to `M.X ◁ g`. -/
theorem compStarBimodIso_naturality_right (M : CondBimod (star a) (star b))
    {N N' : CondBimod (star b) (star c)} (g : N ⟶ N') :
    compWhiskerLeft M g ≫ (compStarBimodIso M N').hom =
      (compStarBimodIso M N).hom ≫ ofHomMap (M.X ◁ g.hom) := by
  apply hom_ext
  change (compι M N ≫ M.X ◁ g.hom ≫ compπ M N') ≫ compι M N' = compι M N ≫ M.X ◁ g.hom
  rw [Category.assoc, Category.assoc, compπ_compι_star, Category.comp_id]

/-- Μ. `comp (ofHom c) (ofHom d) ≅ ofHom (c ≫ d)`: composition of `Kar(𝓑)` at the base
points is the composition of `𝓑`. -/
noncomputable def compOfHomIso (f : a ⟶ b) (g : b ⟶ c) :
    comp (ofHom f) (ofHom g) ≅ ofHom (f ≫ g) :=
  compStarBimodIso (ofHom f) (ofHom g)

/-- `compOfHomIso` is natural in the first 1-morphism: it carries `ofHomMap φ ▷ ofHom g` to
`ofHomMap (φ ▷ g)`. -/
theorem compOfHomIso_naturality_left {f f' : a ⟶ b} (φ : f ⟶ f') (g : b ⟶ c) :
    compWhiskerRight (ofHomMap φ) (ofHom g) ≫ (compOfHomIso f' g).hom =
      (compOfHomIso f g).hom ≫ ofHomMap (φ ▷ g) :=
  compStarBimodIso_naturality_left (ofHomMap φ) (ofHom g)

/-- `compOfHomIso` is natural in the second 1-morphism: it carries `ofHom f ◁ ofHomMap ψ` to
`ofHomMap (f ◁ ψ)`. -/
theorem compOfHomIso_naturality_right (f : a ⟶ b) {g g' : b ⟶ c} (ψ : g ⟶ g') :
    compWhiskerLeft (ofHom f) (ofHomMap ψ) ≫ (compOfHomIso f g').hom =
      (compOfHomIso f g).hom ≫ ofHomMap (f ◁ ψ) :=
  compStarBimodIso_naturality_right (ofHom f) (ofHomMap ψ)

end StarComp

section Formulas

variable [HomSplitting B] {P Q R S : KarObj B}

/-- The underlying 2-morphism of the associator `(M ∘ N) ∘ O ⟶ M ∘ (N ∘ O)` of `Kar(𝓑)`, by the
formula `ι ≫ ι ▷ O.X ≫ α ≫ M.X ◁ π ≫ π`. -/
noncomputable def assocHom (M : CondBimod P Q) (N : CondBimod Q R) (O : CondBimod R S) :
    compX (comp M N) O ⟶ compX M (comp N O) :=
  compι (comp M N) O ≫ compι M N ▷ O.X ≫ (α_ M.X N.X O.X).hom ≫ M.X ◁ compπ N O ≫
    compπ M (comp N O)

/-- The underlying 2-morphism of the left unitor `regular P ∘ M ⟶ M` of `Kar(𝓑)`, by the
formula `ι ≫ M.actL`. -/
noncomputable def leftUnitorHom (M : CondBimod P Q) : compX (regular P) M ⟶ M.X :=
  compι (regular P) M ≫ M.actL

/-- The underlying 2-morphism of the right unitor `M ∘ regular Q ⟶ M` of `Kar(𝓑)`, by the
formula `ι ≫ M.actR`. -/
noncomputable def rightUnitorHom (M : CondBimod P Q) : compX M (regular Q) ⟶ M.X :=
  compι M (regular Q) ≫ M.actR

end Formulas

section Coherence

variable [HomSplitting B] {a b c d : B}

/-- Associativity of μ. With `μ M N := compπ M N` and the associator `assocHom`, for
bimodules between base points: `μ M N ▷ O ≫ μ (M ∘ N) O ≫ α_Kar = α ≫ M ◁ μ N O ≫ μ M (N ∘ O)`,
the form of `Functor.LaxMonoidal.associativity`. -/
theorem starμ_associativity (M : CondBimod (star a) (star b))
    (N : CondBimod (star b) (star c)) (O : CondBimod (star c) (star d)) :
    compπ M N ▷ O.X ≫ compπ (comp M N) O ≫ assocHom M N O =
      (α_ M.X N.X O.X).hom ≫ M.X ◁ compπ N O ≫ compπ M (comp N O) := by
  unfold assocHom
  erw [compπ_compι_star_assoc (comp M N) O, ← comp_whiskerRight_assoc, compπ_compι_star]
  rw [id_whiskerRight, Category.id_comp]

/-- Left unitality. With `ε := 𝟙 (𝟙 a)`, `μ := compπ` and the left unitor
`leftUnitorHom`: `λ_ M.X = ε ▷ M.X ≫ μ (regular ⋆) M ≫ λ_Kar`, the form of
`Functor.LaxMonoidal.left_unitality`. -/
theorem starμ_left_unitality (M : CondBimod (star a) (star b)) :
    (λ_ M.X).hom = 𝟙 (𝟙 a) ▷ M.X ≫ compπ (regular (star a)) M ≫ leftUnitorHom M := by
  unfold leftUnitorHom
  rw [id_whiskerRight, Category.id_comp]
  erw [compπ_compι_star_assoc]
  rw [actL_eq_of_star]

/-- Right unitality. With `ε := 𝟙 (𝟙 b)`, `μ := compπ` and the right unitor
`rightUnitorHom`: `ρ_ M.X = M.X ◁ ε ≫ μ M (regular ⋆) ≫ ρ_Kar`, the form of
`Functor.LaxMonoidal.right_unitality`. -/
theorem starμ_right_unitality (M : CondBimod (star a) (star b)) :
    (ρ_ M.X).hom = M.X ◁ 𝟙 (𝟙 b) ≫ compπ M (regular (star b)) ≫ rightUnitorHom M := by
  unfold rightUnitorHom
  rw [whiskerLeft_id, Category.id_comp]
  erw [compπ_compι_star_assoc]
  rw [actR_eq_of_star]

end Coherence

section Condensate

variable (P : KarObj B)

/-- The bimodule `P → star P.obj` on `P.e`: the left structure of `P.e` over itself
(`mul`, `comul`) and the right unitor with its inverse. In `Condensation (star P.obj) P` it is
the 1-cell `g : P ⟶ ⋆`. -/
def toStar : CondBimod P (star P.obj) where
  X := P.e
  actL := P.m.mul
  coactL := P.m.comul
  actR := (ρ_ P.e).hom
  coactR := (ρ_ P.e).inv
  coactL_actL := P.m.comul_mul
  coactR_actR := Iso.inv_hom_id _
  mul_actL := by
    rw [← P.m.mul_assoc]
    bicategory
  actR_mul := by bicategory
  coactL_comul := comul_coassoc P.m
  coactR_comul := by bicategory
  actL_coactL := P.m.frobenius_left.symm
  actR_coactR := by bicategory
  actL_actR := by
    change (α_ P.e P.e (𝟙 P.obj)).hom ≫ P.e ◁ (ρ_ P.e).hom ≫ P.m.mul = P.m.mul ▷ 𝟙 P.obj ≫
      (ρ_ P.e).hom
    rw [rightUnitor_naturality]
    bicategory

/-- The bimodule `star P.obj → P` on `P.e`: the left unitor with its inverse and the right
structure of `P.e` over itself (`mul`, `comul`). In `Condensation (star P.obj) P` it is the
1-cell `f : ⋆ ⟶ P`. -/
def fromStar : CondBimod (star P.obj) P where
  X := P.e
  actL := (λ_ P.e).hom
  coactL := (λ_ P.e).inv
  actR := P.m.mul
  coactR := P.m.comul
  coactL_actL := Iso.inv_hom_id _
  coactR_actR := P.m.comul_mul
  mul_actL := by bicategory
  actR_mul := P.m.mul_assoc.symm
  coactL_comul := by bicategory
  coactR_comul := by
    rw [reassoc_of% comul_coassoc P.m]
    bicategory
  actL_coactL := by bicategory
  actR_coactR := P.m.frobenius_right.symm
  actL_actR := by
    change (α_ (𝟙 P.obj) P.e P.e).hom ≫ 𝟙 P.obj ◁ P.m.mul ≫ (λ_ P.e).hom =
      (λ_ P.e).hom ▷ P.e ≫ P.m.mul
    rw [leftUnitor_naturality]
    bicategory

variable [HomSplitting B]

/-- The section `regular P ⟶ comp (toStar P) (fromStar P)`: `comul ≫ π`. It is the
`i` of the retract `𝟙 P ⟶ g ≫ f ⟶ 𝟙 P` in `Condensation (star P.obj) P`. -/
noncomputable def condSection : regular P ⟶ comp (toStar P) (fromStar P) where
  hom := P.m.comul ≫ compπ (toStar P) (fromStar P)
  actL := by
    change P.m.mul ≫ P.m.comul ≫ compπ (toStar P) (fromStar P) =
      P.e ◁ (P.m.comul ≫ compπ (toStar P) (fromStar P)) ≫ compActL (toStar P) (fromStar P)
    unfold compActL
    erw [whiskerLeft_comp, Category.assoc, whiskerLeft_compπ_compι_star,
      ← reassoc_of% P.m.frobenius_left]
    rfl
  actR := by
    change P.m.mul ≫ P.m.comul ≫ compπ (toStar P) (fromStar P) =
      (P.m.comul ≫ compπ (toStar P) (fromStar P)) ▷ P.e ≫ compActR (toStar P) (fromStar P)
    unfold compActR
    erw [comp_whiskerRight, Category.assoc, compπ_compι_star_whiskerRight,
      ← reassoc_of% P.m.frobenius_right]
    rfl

/-- The retraction `comp (toStar P) (fromStar P) ⟶ regular P`: `ι ≫ mul`. It is the `r`
of the retract `𝟙 P ⟶ g ≫ f ⟶ 𝟙 P` in `Condensation (star P.obj) P`. -/
noncomputable def condRetraction : comp (toStar P) (fromStar P) ⟶ regular P where
  hom := compι (toStar P) (fromStar P) ≫ P.m.mul
  actL := by
    change compActL (toStar P) (fromStar P) ≫ compι (toStar P) (fromStar P) ≫ P.m.mul =
      P.e ◁ (compι (toStar P) (fromStar P) ≫ P.m.mul) ≫ P.m.mul
    unfold compActL
    erw [Category.assoc, Category.assoc, Category.assoc, compπ_compι_star_assoc,
      whiskerLeft_comp, Category.assoc, ← P.m.mul_assoc]
    rfl
  actR := by
    change compActR (toStar P) (fromStar P) ≫ compι (toStar P) (fromStar P) ≫ P.m.mul =
      (compι (toStar P) (fromStar P) ≫ P.m.mul) ▷ P.e ≫ P.m.mul
    unfold compActR
    erw [Category.assoc, Category.assoc, Category.assoc, compπ_compι_star_assoc,
      comp_whiskerRight, Category.assoc]
    change _ ≫ (α_ P.e P.e P.e).hom ≫ P.e ◁ P.m.mul ≫ P.m.mul = _
    erw [← P.m.mul_assoc, Iso.hom_inv_id_assoc]
    rfl

/-- The section followed by the retraction is the identity of `regular P`: the composite
is `comul ≫ relIdem ≫ mul = comul ≫ mul = 𝟙`. -/
theorem condSection_condRetraction :
    condSection P ≫ condRetraction P = 𝟙 (regular P) := by
  apply hom_ext
  change (P.m.comul ≫ compπ (toStar P) (fromStar P)) ≫ compι (toStar P) (fromStar P) ≫
    P.m.mul = 𝟙 P.e
  erw [Category.assoc, compπ_compι_star_assoc, P.m.comul_mul]

/-- `regular P`, the identity 1-cell of `P`, is a retract of
`comp (toStar P) (fromStar P)`, the composite `g ≫ f` of `Condensation (star P.obj) P` with
`f := fromStar P` and `g := toStar P`. -/
noncomputable def condensateRetract : Retract (regular P) (comp (toStar P) (fromStar P)) where
  i := condSection P
  r := condRetraction P
  retract := condSection_condRetraction P

end Condensate

namespace CondBimod

section Split

variable {P Q : KarObj B} {M : CondBimod P Q} (p : M ⟶ M) (s : IdemSplitting p.hom)

/-- The inclusion of a splitting of `p.hom` is fixed by `p.hom`. -/
@[reassoc]
theorem splitι_p : s.ι ≫ p.hom = s.ι :=
  calc s.ι ≫ p.hom = s.ι ≫ s.π ≫ s.ι := by rw [s.π_ι]
    _ = s.ι := by rw [← Category.assoc, s.ι_π, Category.id_comp]

/-- The projection of a splitting of `p.hom` absorbs `p.hom`. -/
@[reassoc]
theorem p_splitπ : p.hom ≫ s.π = s.π :=
  calc p.hom ≫ s.π = (s.π ≫ s.ι) ≫ s.π := by rw [s.π_ι]
    _ = s.π := by rw [Category.assoc, s.ι_π, Category.comp_id]

/-- The left action on the image of `p`: `P.e ◁ ι ≫ M.actL ≫ π`. -/
def splitActL : P.e ≫ s.Y ⟶ s.Y :=
  P.e ◁ s.ι ≫ M.actL ≫ s.π

/-- The left coaction on the image of `p`: `ι ≫ M.coactL ≫ P.e ◁ π`. -/
def splitCoactL : s.Y ⟶ P.e ≫ s.Y :=
  s.ι ≫ M.coactL ≫ P.e ◁ s.π

/-- The right action on the image of `p`: `ι ▷ Q.e ≫ M.actR ≫ π`. -/
def splitActR : s.Y ≫ Q.e ⟶ s.Y :=
  s.ι ▷ Q.e ≫ M.actR ≫ s.π

/-- The right coaction on the image of `p`: `ι ≫ M.coactR ≫ π ▷ Q.e`. -/
def splitCoactR : s.Y ⟶ s.Y ≫ Q.e :=
  s.ι ≫ M.coactR ≫ s.π ▷ Q.e

/-- On the image of `p`, the left coaction is a section of the left action. -/
theorem splitCoactL_actL : splitCoactL p s ≫ splitActL p s = 𝟙 s.Y := by
  unfold splitCoactL splitActL
  simp only [Category.assoc]
  rw [← whiskerLeft_comp_assoc, s.π_ι, ← Hom.actL_assoc p, M.coactL_actL_assoc, p_splitπ,
    s.ι_π]

/-- On the image of `p`, the right coaction is a section of the right action. -/
theorem splitCoactR_actR : splitCoactR p s ≫ splitActR p s = 𝟙 s.Y := by
  unfold splitCoactR splitActR
  simp only [Category.assoc]
  rw [← comp_whiskerRight_assoc, s.π_ι, ← Hom.actR_assoc p, M.coactR_actR_assoc, p_splitπ,
    s.ι_π]

/-- On the image of `p`, the left action is associative. -/
theorem splitMul_actL : P.m.mul ▷ s.Y ≫ splitActL p s =
    (α_ P.e P.e s.Y).hom ≫ P.e ◁ splitActL p s ≫ splitActL p s := by
  calc P.m.mul ▷ s.Y ≫ splitActL p s
      = (P.m.mul ▷ s.Y ≫ P.e ◁ s.ι) ≫ M.actL ≫ s.π := by
        unfold splitActL
        simp only [Category.assoc]
    _ = ((P.e ≫ P.e) ◁ s.ι ≫ P.m.mul ▷ M.X) ≫ M.actL ≫ s.π := by
        rw [whisker_exchange]
    _ = (P.e ≫ P.e) ◁ s.ι ≫ (α_ P.e P.e M.X).hom ≫ P.e ◁ M.actL ≫ M.actL ≫ s.π := by
        rw [Category.assoc, reassoc_of% M.mul_actL]
    _ = (α_ P.e P.e s.Y).hom ≫ P.e ◁ (P.e ◁ s.ι ≫ M.actL) ≫ M.actL ≫ p.hom ≫ s.π := by
        rw [p_splitπ]
        bicategory
    _ = (α_ P.e P.e s.Y).hom ≫ P.e ◁ (P.e ◁ s.ι ≫ M.actL) ≫ P.e ◁ (s.π ≫ s.ι) ≫ M.actL ≫
          s.π := by
        rw [s.π_ι, Hom.actL_assoc p]
    _ = (α_ P.e P.e s.Y).hom ≫ P.e ◁ splitActL p s ≫ splitActL p s := by
        unfold splitActL
        bicategory

/-- On the image of `p`, the right action is associative. -/
theorem splitActR_mul : s.Y ◁ Q.m.mul ≫ splitActR p s =
    (α_ s.Y Q.e Q.e).inv ≫ splitActR p s ▷ Q.e ≫ splitActR p s := by
  calc s.Y ◁ Q.m.mul ≫ splitActR p s
      = (s.Y ◁ Q.m.mul ≫ s.ι ▷ Q.e) ≫ M.actR ≫ s.π := by
        unfold splitActR
        simp only [Category.assoc]
    _ = (s.ι ▷ (Q.e ≫ Q.e) ≫ M.X ◁ Q.m.mul) ≫ M.actR ≫ s.π := by
        rw [whisker_exchange]
    _ = s.ι ▷ (Q.e ≫ Q.e) ≫ (α_ M.X Q.e Q.e).inv ≫ M.actR ▷ Q.e ≫ M.actR ≫ s.π := by
        rw [Category.assoc, reassoc_of% M.actR_mul]
    _ = (α_ s.Y Q.e Q.e).inv ≫ (s.ι ▷ Q.e ≫ M.actR) ▷ Q.e ≫ M.actR ≫ p.hom ≫ s.π := by
        rw [p_splitπ]
        bicategory
    _ = (α_ s.Y Q.e Q.e).inv ≫ (s.ι ▷ Q.e ≫ M.actR) ▷ Q.e ≫ (s.π ≫ s.ι) ▷ Q.e ≫ M.actR ≫
          s.π := by
        rw [s.π_ι, Hom.actR_assoc p]
    _ = (α_ s.Y Q.e Q.e).inv ≫ splitActR p s ▷ Q.e ≫ splitActR p s := by
        unfold splitActR
        bicategory

/-- On the image of `p`, the left coaction is coassociative. -/
theorem splitCoactL_comul : splitCoactL p s ≫ P.e ◁ splitCoactL p s =
    splitCoactL p s ≫ P.m.comul ▷ s.Y ≫ (α_ P.e P.e s.Y).hom := by
  calc splitCoactL p s ≫ P.e ◁ splitCoactL p s
      = s.ι ≫ M.coactL ≫ P.e ◁ (s.π ≫ s.ι) ≫ P.e ◁ M.coactL ≫ P.e ◁ P.e ◁ s.π := by
        unfold splitCoactL
        bicategory
    _ = s.ι ≫ (M.coactL ≫ P.e ◁ M.coactL) ≫ P.e ◁ P.e ◁ s.π := by
        rw [s.π_ι, ← Hom.coactL_assoc p, splitι_p_assoc, Category.assoc]
    _ = s.ι ≫ M.coactL ≫ (P.m.comul ▷ M.X ≫ (P.e ≫ P.e) ◁ s.π) ≫ (α_ P.e P.e s.Y).hom := by
        rw [M.coactL_comul]
        bicategory
    _ = s.ι ≫ M.coactL ≫ (P.e ◁ s.π ≫ P.m.comul ▷ s.Y) ≫ (α_ P.e P.e s.Y).hom := by
        rw [← whisker_exchange]
    _ = splitCoactL p s ≫ P.m.comul ▷ s.Y ≫ (α_ P.e P.e s.Y).hom := by
        unfold splitCoactL
        simp only [Category.assoc]

/-- On the image of `p`, the right coaction is coassociative. -/
theorem splitCoactR_comul : splitCoactR p s ≫ splitCoactR p s ▷ Q.e =
    splitCoactR p s ≫ s.Y ◁ Q.m.comul ≫ (α_ s.Y Q.e Q.e).inv := by
  calc splitCoactR p s ≫ splitCoactR p s ▷ Q.e
      = s.ι ≫ M.coactR ≫ (s.π ≫ s.ι) ▷ Q.e ≫ M.coactR ▷ Q.e ≫ s.π ▷ Q.e ▷ Q.e := by
        unfold splitCoactR
        bicategory
    _ = s.ι ≫ (M.coactR ≫ M.coactR ▷ Q.e) ≫ s.π ▷ Q.e ▷ Q.e := by
        rw [s.π_ι, ← Hom.coactR_assoc p, splitι_p_assoc, Category.assoc]
    _ = s.ι ≫ M.coactR ≫ (M.X ◁ Q.m.comul ≫ s.π ▷ (Q.e ≫ Q.e)) ≫ (α_ s.Y Q.e Q.e).inv := by
        rw [M.coactR_comul]
        bicategory
    _ = s.ι ≫ M.coactR ≫ (s.π ▷ Q.e ≫ s.Y ◁ Q.m.comul) ≫ (α_ s.Y Q.e Q.e).inv := by
        rw [whisker_exchange]
    _ = splitCoactR p s ≫ s.Y ◁ Q.m.comul ≫ (α_ s.Y Q.e Q.e).inv := by
        unfold splitCoactR
        simp only [Category.assoc]

/-- On the image of `p`, the left coaction is a map of left modules. -/
theorem splitActL_coactL : splitActL p s ≫ splitCoactL p s =
    P.e ◁ splitCoactL p s ≫ (α_ P.e P.e s.Y).inv ≫ P.m.mul ▷ s.Y := by
  calc splitActL p s ≫ splitCoactL p s
      = P.e ◁ s.ι ≫ M.actL ≫ (s.π ≫ s.ι) ≫ M.coactL ≫ P.e ◁ s.π := by
        unfold splitActL splitCoactL
        simp only [Category.assoc]
    _ = P.e ◁ s.ι ≫ (M.actL ≫ M.coactL) ≫ P.e ◁ s.π := by
        rw [s.π_ι, Hom.coactL_assoc p, ← whiskerLeft_comp, p_splitπ, Category.assoc]
    _ = P.e ◁ s.ι ≫ P.e ◁ M.coactL ≫ (α_ P.e P.e M.X).inv ≫
          (P.m.mul ▷ M.X ≫ P.e ◁ s.π) := by
        rw [M.actL_coactL]
        simp only [Category.assoc]
    _ = P.e ◁ s.ι ≫ P.e ◁ M.coactL ≫ (α_ P.e P.e M.X).inv ≫
          ((P.e ≫ P.e) ◁ s.π ≫ P.m.mul ▷ s.Y) := by
        rw [whisker_exchange]
    _ = P.e ◁ splitCoactL p s ≫ (α_ P.e P.e s.Y).inv ≫ P.m.mul ▷ s.Y := by
        unfold splitCoactL
        bicategory

/-- On the image of `p`, the right coaction is a map of right modules. -/
theorem splitActR_coactR : splitActR p s ≫ splitCoactR p s =
    splitCoactR p s ▷ Q.e ≫ (α_ s.Y Q.e Q.e).hom ≫ s.Y ◁ Q.m.mul := by
  calc splitActR p s ≫ splitCoactR p s
      = s.ι ▷ Q.e ≫ M.actR ≫ (s.π ≫ s.ι) ≫ M.coactR ≫ s.π ▷ Q.e := by
        unfold splitActR splitCoactR
        simp only [Category.assoc]
    _ = s.ι ▷ Q.e ≫ (M.actR ≫ M.coactR) ≫ s.π ▷ Q.e := by
        rw [s.π_ι, Hom.coactR_assoc p, ← comp_whiskerRight, p_splitπ, Category.assoc]
    _ = s.ι ▷ Q.e ≫ M.coactR ▷ Q.e ≫ (α_ M.X Q.e Q.e).hom ≫
          (M.X ◁ Q.m.mul ≫ s.π ▷ Q.e) := by
        rw [M.actR_coactR]
        simp only [Category.assoc]
    _ = s.ι ▷ Q.e ≫ M.coactR ▷ Q.e ≫ (α_ M.X Q.e Q.e).hom ≫
          (s.π ▷ (Q.e ≫ Q.e) ≫ s.Y ◁ Q.m.mul) := by
        rw [whisker_exchange]
    _ = splitCoactR p s ▷ Q.e ≫ (α_ s.Y Q.e Q.e).hom ≫ s.Y ◁ Q.m.mul := by
        unfold splitCoactR
        bicategory

/-- On the image of `p`, the two actions commute. -/
theorem splitActL_actR : (α_ P.e s.Y Q.e).hom ≫ P.e ◁ splitActR p s ≫ splitActL p s =
    splitActL p s ▷ Q.e ≫ splitActR p s := by
  calc (α_ P.e s.Y Q.e).hom ≫ P.e ◁ splitActR p s ≫ splitActL p s
      = (α_ P.e s.Y Q.e).hom ≫ P.e ◁ (s.ι ▷ Q.e) ≫ P.e ◁ M.actR ≫ P.e ◁ (s.π ≫ s.ι) ≫
          M.actL ≫ s.π := by
        unfold splitActR splitActL
        bicategory
    _ = (α_ P.e s.Y Q.e).hom ≫ P.e ◁ (s.ι ▷ Q.e) ≫ P.e ◁ M.actR ≫ M.actL ≫ s.π := by
        rw [s.π_ι, ← Hom.actL_assoc p, p_splitπ]
    _ = (P.e ◁ s.ι) ▷ Q.e ≫ ((α_ P.e M.X Q.e).hom ≫ P.e ◁ M.actR ≫ M.actL) ≫ s.π := by
        bicategory
    _ = (P.e ◁ s.ι) ▷ Q.e ≫ (M.actL ▷ Q.e ≫ M.actR) ≫ s.π := by
        rw [M.actL_actR]
    _ = (P.e ◁ s.ι) ▷ Q.e ≫ M.actL ▷ Q.e ≫ (s.π ≫ s.ι) ▷ Q.e ≫ M.actR ≫ s.π := by
        rw [s.π_ι, ← Hom.actR_assoc p, p_splitπ, Category.assoc]
    _ = splitActL p s ▷ Q.e ≫ splitActR p s := by
        unfold splitActR splitActL
        bicategory

/-- The image of an idempotent 2-cell `p` of bimodules, on a splitting `s` of `p.hom` in `𝓑`:
the underlying 1-morphism `s.Y` with the structure maps of `M` conjugated by `ι` and `π`. -/
def splitBimod : CondBimod P Q where
  X := s.Y
  actL := splitActL p s
  coactL := splitCoactL p s
  actR := splitActR p s
  coactR := splitCoactR p s
  coactL_actL := splitCoactL_actL p s
  coactR_actR := splitCoactR_actR p s
  mul_actL := splitMul_actL p s
  actR_mul := splitActR_mul p s
  coactL_comul := splitCoactL_comul p s
  coactR_comul := splitCoactR_comul p s
  actL_coactL := splitActL_coactL p s
  actR_coactR := splitActR_coactR p s
  actL_actR := splitActL_actR p s

/-- The inclusion `splitBimod p s ⟶ M`, a 2-cell of bimodules on `s.ι`. -/
def splitIncl : splitBimod p s ⟶ M where
  hom := s.ι
  actL := by
    change splitActL p s ≫ s.ι = P.e ◁ s.ι ≫ M.actL
    unfold splitActL
    rw [Category.assoc, Category.assoc, s.π_ι, Hom.actL p, ← whiskerLeft_comp_assoc,
      splitι_p]
  actR := by
    change splitActR p s ≫ s.ι = s.ι ▷ Q.e ≫ M.actR
    unfold splitActR
    rw [Category.assoc, Category.assoc, s.π_ι, Hom.actR p, ← comp_whiskerRight_assoc,
      splitι_p]

/-- The projection `M ⟶ splitBimod p s`, a 2-cell of bimodules on `s.π`. -/
def splitProj : M ⟶ splitBimod p s where
  hom := s.π
  actL := by
    change M.actL ≫ s.π = P.e ◁ s.π ≫ splitActL p s
    unfold splitActL
    rw [← whiskerLeft_comp_assoc, s.π_ι, ← Hom.actL_assoc p, p_splitπ]
  actR := by
    change M.actR ≫ s.π = s.π ▷ Q.e ≫ splitActR p s
    unfold splitActR
    rw [← comp_whiskerRight_assoc, s.π_ι, ← Hom.actR_assoc p, p_splitπ]

/-- The inclusion followed by the projection is the identity of `splitBimod p s`. -/
theorem splitIncl_splitProj : splitIncl p s ≫ splitProj p s = 𝟙 (splitBimod p s) :=
  hom_ext s.ι_π

/-- The projection followed by the inclusion is `p`. -/
theorem splitProj_splitIncl : splitProj p s ≫ splitIncl p s = p :=
  hom_ext s.π_ι

end Split

/-- If every hom category of `𝓑` is idempotent complete, so is every hom category
`CondBimod P Q` of `Kar(𝓑)`: an idempotent 2-cell `p` splits through `splitBimod p s`, built on
a splitting `s` of `p.hom` in `𝓑`. -/
instance homIdempotentComplete [∀ a b : B, IsIdempotentComplete (a ⟶ b)] (P Q : KarObj B) :
    IsIdempotentComplete (CondBimod P Q) := by
  refine ⟨fun M p hp => ?_⟩
  obtain ⟨Y, i, e, h₁, h₂⟩ :=
    IsIdempotentComplete.idempotents_split M.X p.hom (congrArg Hom.hom hp)
  let s : IdemSplitting p.hom := ⟨Y, e, i, h₁, h₂⟩
  exact ⟨splitBimod p s, splitIncl p s, splitProj p s, splitIncl_splitProj p s,
    splitProj_splitIncl p s⟩

end CondBimod

end KarCondensation
