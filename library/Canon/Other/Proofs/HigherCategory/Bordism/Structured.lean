import Canon.Other.Proofs.HigherCategory.Bordism.Framed

/-!
# Bordisms with a tangential structure

A tangential structure is encoded by a space `P` with an action of the orthogonal group, thought of
as the frame space of a vector bundle `ζ` over `X = P / O(n)`: the orthonormal frames of `ζ`, or
`(EG × O(n))/G` for a homomorphism `G → O(n)`. Bordisms with such a structure form a Gamma-space.
-/

open CategoryTheory Opposite Set

namespace Canon.Bordism

variable {n : ℕ} {a b : SimplexCategory} (P : Type) [MulAction (Matrix.orthogonalGroup (Fin n) ℝ) P]

/-- The identification of a pair of a point of `P` and a tuple of vectors with its translates under
the orthogonal group acting on both entries. -/
def structureClassSetoid : Setoid (P × (Fin n → Ambient n)) where
  r x y := ∃ g : Matrix.orthogonalGroup (Fin n) ℝ, g • x.1 = y.1 ∧ frameSMul g x.2 = y.2
  iseqv :=
    { refl := fun x ↦ ⟨1, one_smul _ _, frameSMul_one _⟩
      symm := fun {x y} ⟨g, h₁, h₂⟩ ↦ ⟨g⁻¹, by rw [← h₁, inv_smul_smul],
        by rw [← h₂, ← frameSMul_mul, inv_mul_cancel, frameSMul_one]⟩
      trans := fun {x y z} ⟨g, h₁, h₂⟩ ⟨h, k₁, k₂⟩ ↦ ⟨h * g, by rw [mul_smul, h₁, k₁],
        by rw [frameSMul_mul, h₂, k₂]⟩ }

variable [TopologicalSpace P]

/-- A tangential structure of type `P` on a family of `n`-manifolds: continuously in the point and
the parameter, the class of a pair of a point `u` of `P` and a basis `v` of the vertical tangent
space, up to a simultaneous change by an orthogonal matrix. For the space of orthonormal frames of
a bundle `ζ` over `X` this is a map `f` to `X`, the base point of `u`, with an isomorphism
`u ∘ v⁻¹` of the vertical tangent spaces with the fibres of `f^* ζ`.


-/
@[ext]
structure TangentialStructure (T : Set (Point n a.len)) where
  /-- The class at each point. -/
  cls : T → Quotient (structureClassSetoid (n := n) P)
  continuous_cls : Continuous cls
  linearIndependent : ∀ p u v, cls p = Quotient.mk _ (u, v) → LinearIndependent ℝ v
  span_eq : ∀ (p : T) u v, cls p = Quotient.mk _ (u, v) →
    Submodule.span ℝ (range v) = verticalTangent T p.1

variable {P}

theorem TangentialStructure.continuous_cls_toBase {f : a ⟶ b} {T' : Set (Point n a.len)}
    {T : Set (Point n b.len)} (h : IsOpenPullback f T' T) (σ : TangentialStructure P T) :
    Continuous fun p ↦ σ.cls (h.toBase p) :=
  σ.continuous_cls.comp h.continuous_toBase

theorem TangentialStructure.span_eq_toBase {f : a ⟶ b} {T' : Set (Point n a.len)}
    {T : Set (Point n b.len)} (h : IsOpenPullback f T' T) (σ : TangentialStructure P T) (p : T')
    (u : P) (v : Fin n → Ambient n) (hp : σ.cls (h.toBase p) = Quotient.mk _ (u, v)) :
    Submodule.span ℝ (range v) = verticalTangent T' p.1 :=
  (σ.span_eq _ u v hp).trans (h.verticalTangent_eq p.2).symm

/-- Restriction of a tangential structure along an open pullback. -/
noncomputable def TangentialStructure.pull {f : a ⟶ b} {T' : Set (Point n a.len)}
    {T : Set (Point n b.len)} (h : IsOpenPullback f T' T) (σ : TangentialStructure P T) :
    TangentialStructure P T' where
  cls p := σ.cls (h.toBase p)
  continuous_cls := σ.continuous_cls_toBase h
  linearIndependent _ u v hp := σ.linearIndependent _ u v hp
  span_eq := σ.span_eq_toBase h

variable (P) in
/-- Tangential structures of type `P` as a kind of structure on families of manifolds. -/
noncomputable def tangentialStructure : FamilyPresheaf n :=
  FamilyPresheaf.ofPull
    (fun _ T ↦ TangentialStructure P T)
    (fun h σ ↦ σ.pull h)
    (fun σ ↦ TangentialStructure.ext
      (funext fun p ↦ congrArg σ.cls (IsOpenPullback.toBase_refl _ p)))
    (fun h h' σ ↦ TangentialStructure.ext (funext fun p ↦
      congrArg σ.cls (IsOpenPullback.toBase_comp h h' p)))

theorem Framing.continuous_mk {T : Set (Point n a.len)} (u : C(TopologicalSimplex a.len, P))
    (φ : Framing T) :
    Continuous fun p : T ↦ Quotient.mk (structureClassSetoid P) (u p.1.2, φ.vec p) :=
  continuous_quotient_mk'.comp
    ((u.continuous.comp (continuous_snd.comp continuous_subtype_val)).prodMk φ.continuous_vec)

theorem Framing.span_eq_of_mk_eq {T : Set (Point n a.len)} (u : C(TopologicalSimplex a.len, P))
    (φ : Framing T) (p : T) (u' : P) (v : Fin n → Ambient n)
    (hp : Quotient.mk (structureClassSetoid P) (u p.1.2, φ.vec p) = Quotient.mk _ (u', v)) :
    Submodule.span ℝ (range v) = verticalTangent T p.1 := by
  obtain ⟨g, -, rfl⟩ := Quotient.exact hp
  exact (span_range_frameSMul _ _).trans (φ.span_eq p)

/-- The tangential structure given by a family of points of `P` and a framing. -/
noncomputable def TangentialStructure.ofFraming {T : Set (Point n a.len)}
    (u : C(TopologicalSimplex a.len, P)) (φ : Framing T) : TangentialStructure P T where
  cls p := Quotient.mk _ (u p.1.2, φ.vec p)
  continuous_cls := φ.continuous_mk u
  linearIndependent p u' v hp := by
    obtain ⟨g, -, rfl⟩ := Quotient.exact hp
    exact (φ.changeBy (ContinuousMap.const _ g)).linearIndependent p
  span_eq := φ.span_eq_of_mk_eq u

theorem TangentialStructure.ofFraming_changeBy {T : Set (Point n a.len)}
    [ContinuousSMul (Matrix.orthogonalGroup (Fin n) ℝ) P]
    (g : C(TopologicalSimplex a.len, Matrix.orthogonalGroup (Fin n) ℝ))
    (u : C(TopologicalSimplex a.len, P)) (φ : Framing T) :
    TangentialStructure.ofFraming ⟨fun s ↦ g s • u s, g.continuous.smul u.continuous⟩
      (φ.changeBy g) = TangentialStructure.ofFraming u φ :=
  TangentialStructure.ext (funext fun p ↦
    (Quotient.sound ⟨g p.1.2, rfl, rfl⟩ : Quotient.mk (structureClassSetoid (n := n) P)
      (u p.1.2, φ.vec p) = _).symm)

end Canon.Bordism

namespace Canon

open Bordism

/-- The Gamma-space of bordisms with a tangential structure given by a space `P` with an action
of the orthogonal group. -/
noncomputable abbrev PBordStructured (n : ℕ) (P : Type) [TopologicalSpace P]
    [MulAction (Matrix.orthogonalGroup (Fin n) ℝ) P] : GammaSpace n :=
  StructuredFamily.gammaSpace (tangentialStructure P)

variable {n : ℕ}

section Bundle

open Bundle

variable {B : Type} [TopologicalSpace B] (ζ : B → Type) [∀ x, NormedAddCommGroup (ζ x)]
  [∀ x, InnerProductSpace ℝ (ζ x)] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) ζ)]

variable (n) in
/-- The Gamma-space of `(X, ζ)`-structured bordisms, for a vector bundle `ζ` of rank `n` with an
inner product: the tangential structures given by the space of orthonormal frames of `ζ`.


-/
noncomputable def PBordBundleStructured [FiberBundle (EuclideanSpace ℝ (Fin n)) ζ]
    [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) ζ]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) ζ] : GammaSpace n :=
  PBordStructured n (OrthonormalFrame n ζ)

end Bundle

section AssociatedFrame

variable {G X : Type} [Group G] [MulAction G X] (χ : G →* Matrix.orthogonalGroup (Fin n) ℝ)

/-- The relation identifying `(h • x, g)` with `(x, g * χ h)`. -/
def associatedFrameSetoid : Setoid (X × Matrix.orthogonalGroup (Fin n) ℝ) where
  r a b := ∃ h : G, a.1 = h • b.1 ∧ a.2 * χ h = b.2
  iseqv :=
    { refl := fun a ↦ ⟨1, by simp⟩
      symm := fun {a b} ⟨h, h₁, h₂⟩ ↦ ⟨h⁻¹, by simp [h₁], by simp [← h₂, mul_assoc]⟩
      trans := fun {a b c} ⟨h, h₁, h₂⟩ ⟨k, k₁, k₂⟩ ↦
        ⟨h * k, by simp [h₁, k₁, mul_smul], by simp [← k₂, ← h₂, mul_assoc]⟩ }

/-- The frame space `(X × O(n))/G` of a space `X` with a `G`-action and a homomorphism
`χ : G → O(n)`: `(h • x, g)` is identified with `(x, g * χ h)`, and `O(n)` acts by left
multiplication on the second factor. For a free `G`-space `X` such as `EG` these are the frames of
the bundle over `X/G` determined by `χ`. -/
def AssociatedFrame (X : Type) [MulAction G X] : Type :=
  Quotient (associatedFrameSetoid (X := X) χ)

namespace AssociatedFrame

variable {χ}

/-- The class of a pair. -/
def mk (p : X × Matrix.orthogonalGroup (Fin n) ℝ) : AssociatedFrame χ X := Quotient.mk _ p

instance : MulAction (Matrix.orthogonalGroup (Fin n) ℝ) (AssociatedFrame χ X) where
  smul g := Quotient.map (fun p ↦ (p.1, g * p.2)) fun a b ⟨h, h₁, h₂⟩ ↦
    ⟨h, h₁, by rw [mul_assoc, h₂]⟩
  one_smul q := Quotient.inductionOn q fun p ↦ congrArg (Quotient.mk _) (by simp)
  mul_smul g h q := Quotient.inductionOn q fun p ↦ congrArg (Quotient.mk _) (by simp [mul_assoc])

theorem smul_mk (h : G) (x : X) : mk (χ := χ) (h • x, 1) = χ h • mk (χ := χ) (x, 1) :=
  Quotient.sound ⟨h, rfl, by simp⟩

variable [TopologicalSpace X]

instance : TopologicalSpace (AssociatedFrame χ X) :=
  inferInstanceAs (TopologicalSpace (Quotient (associatedFrameSetoid (X := X) χ)))

theorem isOpenQuotientMap_mk [ContinuousConstSMul G X] :
    IsOpenQuotientMap (mk (X := X) (χ := χ)) := by
  refine ⟨Quotient.mk_surjective, continuous_quotient_mk', fun U hU ↦ isOpen_coinduced.2 ?_⟩
  have : Quotient.mk (associatedFrameSetoid (X := X) χ) ⁻¹' (mk '' U) =
      ⋃ h : G, (fun p ↦ (h • p.1, p.2 * χ h⁻¹)) ⁻¹' U := by
    ext p
    simp only [Set.mem_preimage, Set.mem_iUnion]
    constructor
    · rintro ⟨u, hu, h⟩
      obtain ⟨k, k₁, k₂⟩ := Quotient.exact h
      exact ⟨k, by simpa [← k₁, ← k₂, mul_assoc] using hu⟩
    · rintro ⟨k, hk⟩
      exact ⟨_, hk, Quotient.sound ⟨k, rfl, by simp [mul_assoc]⟩⟩
  show IsOpen (Quotient.mk (associatedFrameSetoid (X := X) χ) ⁻¹' (mk '' U))
  rw [this]
  exact isOpen_iUnion fun h ↦ hU.preimage
    (((continuous_const_smul h).comp continuous_fst).prodMk (continuous_snd.mul continuous_const))

instance [ContinuousConstSMul G X] :
    ContinuousSMul (Matrix.orthogonalGroup (Fin n) ℝ) (AssociatedFrame χ X) := by
  refine ⟨(IsOpenQuotientMap.id.prodMap isOpenQuotientMap_mk).continuous_comp_iff.1 ?_⟩
  exact continuous_quotient_mk'.comp ((continuous_fst.comp continuous_snd).prodMk
    (continuous_fst.mul (continuous_snd.comp continuous_snd)))

end AssociatedFrame

end AssociatedFrame

variable {G : Type} [Group G] (χ : G →* Matrix.orthogonalGroup (Fin n) ℝ) (X : Type)
  [TopologicalSpace X] [MulAction G X]

/-- The Gamma-space `PBord^{(X, E)}` of bordisms structured by the frames `(X × O(n))/G` of a
`G`-space `X` and a homomorphism `χ : G → O(n)`: for a free action these are the frames of the
bundle `E = (X × ℝⁿ)/G` on `X / G`. For `X = EG` the structures are the `G`-structures, and the
`(∞, n)`-category of `G`-structured bordisms is the completion of this Gamma-space.


-/
noncomputable def PBordGroupStructured : GammaSpace n :=
  PBordStructured n (AssociatedFrame χ X)

end Canon
