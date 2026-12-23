/-
Elements of von Neumann algebras without their structure.
-/
import Canon.Lemmas.VonNeumann.NormalHom.Range
import Canon.Lemmas.VonNeumann.SpatialTensor.Normal

/-!
# Elements without their structure

What a composition of normal homomorphisms does to the factors of a tensor product is a matter of
functions between sets. Here the elements of an algebra form a type of their own, on which no ring
is found, so that such a computation never compares the rings of operators.

## Main definitions

* `VonNeumannAlgebra.Element`: the elements of an algebra.
* `VonNeumannAlgebra.NormalStarAlgHom.onElement`: a normal homomorphism as a function of elements.
* `VonNeumannAlgebra.IsTensorHom`: what a tensor product of homomorphisms does to the factors.
-/

universe u

noncomputable section

namespace VonNeumannAlgebra

variable {H K L H' K' : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
  [NormedAddCommGroup K'] [InnerProductSpace ℂ K'] [CompleteSpace K']

/-- The elements of an algebra. -/
def Element (M : VonNeumannAlgebra H) : Type u := M.toStarSubalgebra

variable {M : VonNeumannAlgebra H} {N : VonNeumannAlgebra K} {R : VonNeumannAlgebra L}
  {M' : VonNeumannAlgebra H'} {N' : VonNeumannAlgebra K'}

/-- A normal homomorphism as a function of elements. -/
def NormalStarAlgHom.onElement (f : NormalStarAlgHom M N) : Element M → Element N := f

variable (N) in
/-- The element `x ⊗ 1`. -/
def leftElement : Element M → Element (spatialTensor M N) := leftFactor N

variable (M) in
/-- The element `1 ⊗ y`. -/
def rightElement : Element N → Element (spatialTensor M N) := rightFactor M

/-- The identity fixes each element. -/
theorem NormalStarAlgHom.onElement_id (x : Element M) : (NormalStarAlgHom.id M).onElement x = x :=
  rfl

/-- A composition is applied in turn. -/
theorem NormalStarAlgHom.onElement_comp {g : NormalStarAlgHom N R} {f : NormalStarAlgHom M N}
    {x : Element M} {y : Element N} {z : Element R} (hf : f.onElement x = y)
    (hg : g.onElement y = z) : (g.comp f).onElement x = z :=
  hg ▸ hf ▸ rfl

/-- The identity is bijective. -/
theorem NormalStarAlgHom.bijective_onElement_id :
    Function.Bijective (NormalStarAlgHom.id M).onElement :=
  Function.bijective_id

/-- A composition of bijective homomorphisms is bijective. -/
theorem NormalStarAlgHom.bijective_onElement_comp {g : NormalStarAlgHom N R}
    {f : NormalStarAlgHom M N} (hg : Function.Bijective g.onElement)
    (hf : Function.Bijective f.onElement) : Function.Bijective (g.comp f).onElement :=
  hg.comp hf

/-- A bijective homomorphism has an inverse. -/
theorem NormalStarAlgHom.exists_onElement_inverse (f : NormalStarAlgHom M N)
    (hf : Function.Bijective f.onElement) :
    ∃ g : NormalStarAlgHom N M, (∀ x y, f.onElement x = y → g.onElement y = x) ∧
      ∀ x y, g.onElement y = x → f.onElement x = y :=
  (f.exists_inverse hf).elim fun g hg =>
    ⟨g, fun x _ h => h ▸ congrFun (congrArg onElement hg.1) x,
      fun _ y h => h ▸ congrFun (congrArg onElement hg.2) y⟩

/-- The operator of an element. -/
def Element.val : Element M → (H →L[ℂ] H) := fun x : M.toStarSubalgebra => x

/-- Elements with the same operator are equal. -/
theorem Element.ext {x y : Element M} (h : x.val = y.val) : x = y := Subtype.ext h

/-- A unitary that carries one algebra onto another gives an isomorphism. -/
theorem exists_onElement_conj (e : H ≃ₗᵢ[ℂ] K) (h : ∀ T, e.conjStarAlgEquiv T ∈ N ↔ T ∈ M) :
    ∃ Φ : NormalStarAlgHom M N, Function.Bijective Φ.onElement ∧
      ∀ x, (Φ.onElement x).val = e.conjStarAlgEquiv x.val :=
  ⟨.ofRep (conjRep M e) (isNormalMap_conjRep M e) fun x => (h x.1).2 x.2,
    ⟨fun _ _ hxy => Element.ext (EquivLike.injective e.conjStarAlgEquiv
      (congrArg Element.val hxy)),
    fun w => (EquivLike.surjective e.conjStarAlgEquiv w.val).elim fun T hT =>
      ⟨⟨T, (h T).1 (hT ▸ w.2)⟩, Element.ext hT⟩⟩, fun _ => rfl⟩

/-- What the tensor product of `f` and `g` does to the factors. -/
def IsTensorHom (f : NormalStarAlgHom M M') (g : NormalStarAlgHom N N')
    (Φ : NormalStarAlgHom (spatialTensor M N) (spatialTensor M' N')) : Prop :=
  (∀ x, Φ.onElement (leftElement N x) = leftElement N' (f.onElement x)) ∧
    ∀ y, Φ.onElement (rightElement M y) = rightElement M' (g.onElement y)

/-- Homomorphisms have a tensor product. -/
theorem exists_isTensorHom (f : NormalStarAlgHom M M') (g : NormalStarAlgHom N N') :
    ∃ Φ, IsTensorHom f g Φ :=
  NormalStarAlgHom.exists_tensor f g

/-- Homomorphisms of a tensor product with the same values on the factors are equal. -/
theorem onElement_ext {Φ Ψ : NormalStarAlgHom (spatialTensor M N) R}
    (hl : ∀ x, Φ.onElement (leftElement N x) = Ψ.onElement (leftElement N x))
    (hr : ∀ y, Φ.onElement (rightElement M y) = Ψ.onElement (rightElement M y)) : Φ = Ψ :=
  spatialTensor_hom_ext hl hr

/-- The tensor product of left inverses is a left inverse. -/
theorem IsTensorHom.leftInverse {f : NormalStarAlgHom M M'} {g : NormalStarAlgHom N N'}
    {f' : NormalStarAlgHom M' M} {g' : NormalStarAlgHom N' N}
    {Φ : NormalStarAlgHom (spatialTensor M N) (spatialTensor M' N')}
    {Ψ : NormalStarAlgHom (spatialTensor M' N') (spatialTensor M N)} (hΦ : IsTensorHom f g Φ)
    (hΨ : IsTensorHom f' g' Ψ) (hf : ∀ x, f'.onElement (f.onElement x) = x)
    (hg : ∀ y, g'.onElement (g.onElement y) = y) (w : Element (spatialTensor M N)) :
    Ψ.onElement (Φ.onElement w) = w :=
  have h : Ψ.comp Φ = .id (spatialTensor M N) := onElement_ext
    (fun x => NormalStarAlgHom.onElement_comp (hΦ.1 x)
      ((hΨ.1 _).trans (congrArg (leftElement N) (hf x))))
    (fun y => NormalStarAlgHom.onElement_comp (hΦ.2 y)
      ((hΨ.2 _).trans (congrArg (rightElement M) (hg y))))
  congrFun (congrArg NormalStarAlgHom.onElement h) w

/-- Isomorphisms have a tensor product, which is one. -/
theorem exists_bijective_isTensorHom (f : NormalStarAlgHom M M') (g : NormalStarAlgHom N N')
    (hf : Function.Bijective f.onElement) (hg : Function.Bijective g.onElement) :
    ∃ Φ, Function.Bijective (NormalStarAlgHom.onElement Φ) ∧ IsTensorHom f g Φ := by
  obtain ⟨f', hf', hf''⟩ := f.exists_onElement_inverse hf
  obtain ⟨g', hg', hg''⟩ := g.exists_onElement_inverse hg
  obtain ⟨Φ, hΦ⟩ := exists_isTensorHom f g
  obtain ⟨Ψ, hΨ⟩ := exists_isTensorHom f' g'
  exact ⟨Φ, ⟨Function.LeftInverse.injective
      (hΦ.leftInverse hΨ (fun _ => hf' _ _ rfl) fun _ => hg' _ _ rfl),
    Function.RightInverse.surjective
      (hΨ.leftInverse hΦ (fun _ => hf'' _ _ rfl) fun _ => hg'' _ _ rfl)⟩, hΦ⟩

end VonNeumannAlgebra
