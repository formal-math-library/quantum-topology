import Canon.Lemmas.Soergel.Singular.BalancedRing
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.UniversalRing

/-!
# The ring of a glued web

A map of webs gives a homomorphism of their rings. If the vertices and edges of a web come from two
webs, its ring is the tensor product of their rings over the polynomials of the common edges.

## Main definitions

* `WebsterWilliamson.Web.Hom.ringMap`: the homomorphism of a map of webs.

## Main results

* `WebsterWilliamson.Web.IsGlued.exists_balancedEquiv`: the ring of a glued web.
-/

open MvPolynomial Soergel

noncomputable section

namespace WebsterWilliamson.Web

variable {N : ℕ} {W W₁ W₂ : Web N} {R : Type} [CommRing R] {B : Type*} [CommRing B] [Algebra R B]

theorem edgeClass_congr {x y : W.Edge} (h : x = y) {p : MvPolynomial (Fin N) R}
    (hx : p ∈ blockInvariants R (W.edge x)) (hy : p ∈ blockInvariants R (W.edge y)) :
    W.edgeClass R x ⟨p, hx⟩ = W.edgeClass R y ⟨p, hy⟩ := by
  subst h
  rfl

/-- The class of a polynomial in symmetric polynomials. -/
theorem edgeClass_aeval {κ : Type*} {x : W.Edge} {v : κ → MvPolynomial (Fin N) R}
    (hv : ∀ y, v y ∈ blockInvariants R (W.edge x)) (g : MvPolynomial κ R)
    (h : aeval v g ∈ blockInvariants R (W.edge x)) :
    W.edgeClass R x ⟨_, h⟩ = aeval (fun y ↦ W.edgeClass R x ⟨v y, hv y⟩) g := by
  let v' (y : κ) : blockInvariants R (W.edge x) := ⟨v y, hv y⟩
  have : (⟨_, h⟩ : blockInvariants R (W.edge x)) = aeval v' g :=
    Subtype.ext (comp_aeval_apply v' (blockInvariants R (W.edge x)).val g).symm
  rw [this]
  exact comp_aeval_apply v' (W.edgeClass R x) g

/-- A polynomial that is symmetric in the blocks of a vertex has the same class on both sides. -/
theorem edgeClass_left_eq_right (a : W.Vertex) {p : MvPolynomial (Fin N) R}
    (hp : p ∈ blockInvariants R (W.vertex a)) :
    W.edgeClass R (W.left a) ⟨p, blockInvariants_mono (W.vertex_eq_of_left a) hp⟩ =
      W.edgeClass R (W.right a) ⟨p, blockInvariants_mono (W.vertex_eq_of_right a) hp⟩ :=
  congrArg (fun φ : blockInvariants R (W.vertex a) →ₐ[R] W.ring R ↦ φ ⟨p, hp⟩)
    (W.edgeClass_comp R a)

/-- Homomorphisms out of the ring of a web agree, if they agree on the classes of the edges. -/
theorem ring_hom_ext [IsDomain R] [Fintype W.Edge] {φ ψ : W.ring R →ₐ[R] B}
    (h : ∀ x p, φ (W.edgeClass R x p) = ψ (W.edgeClass R x p)) : φ = ψ :=
  Ideal.Quotient.algHom_ext _ (W.symmetricPolynomials_hom_ext fun x ↦ AlgHom.ext (h x))

/-- Families of homomorphisms from the symmetric polynomials of the edges that agree at the vertices
factor through the ring. -/
theorem exists_algHom [IsDomain R] [Fintype W.Edge]
    (ψ : ∀ x, blockInvariants R (W.edge x) →ₐ[R] B)
    (h : ∀ a p hl hr, p ∈ blockInvariants R (W.vertex a) →
      ψ (W.left a) ⟨p, hl⟩ = ψ (W.right a) ⟨p, hr⟩) :
    ∃ φ : W.ring R →ₐ[R] B, ∀ x p, φ (W.edgeClass R x p) = ψ x p := by
  obtain ⟨φ, hφ, -⟩ := W.existsUnique_algHom (ψ := ψ) fun a ↦ AlgHom.ext fun p ↦ h a _ _ _ p.2
  exact ⟨φ, fun x ↦ DFunLike.congr_fun (hφ x)⟩

/-- The classes of the edges generate the ring. -/
theorem mem_of_forall_edgeClass_mem [IsDomain R] [Fintype W.Edge] (S : Subalgebra R (W.ring R))
    (h : ∀ x p, W.edgeClass R x p ∈ S) (z : W.ring R) : z ∈ S := by
  obtain ⟨φ, hφ⟩ := W.exists_algHom (B := S) (fun x ↦ (W.edgeClass R x).codRestrict S (h x))
    fun a p _ _ hp ↦ Subtype.ext (W.edgeClass_left_eq_right a hp)
  have h' : S.val.comp φ = .id R _ := ring_hom_ext fun x p ↦ congrArg Subtype.val (hφ x p)
  have hz : (φ z).1 = z := DFunLike.congr_fun h' z
  exact hz ▸ (φ z).2

section RingMap

variable [IsDomain R] [Fintype W₁.Edge] (f : W.Hom W₁)

variable (R) in
theorem Hom.exists_ringMap : ∃ φ : W₁.ring R →ₐ[R] W.ring R, ∀ x p hp,
    φ (W₁.edgeClass R x p) = W.edgeClass R (f.edge x) ⟨p.1, hp⟩ := by
  obtain ⟨φ, hφ⟩ := W₁.exists_algHom (B := W.ring R) (fun x ↦ (W.edgeClass R (f.edge x)).comp
    (Subalgebra.inclusion (blockInvariants_mono (f.edge_eq x)))) fun a p hl hr hp ↦ by
      have hp' := blockInvariants_mono (f.vertex_eq a) hp
      exact (edgeClass_congr (f.left_vertex a).symm _ _).trans
        ((W.edgeClass_left_eq_right _ hp').trans (edgeClass_congr (f.right_vertex a) _ _))
  exact ⟨φ, fun x p _ ↦ hφ x p⟩

variable (R) in
/-- The homomorphism of the rings that a map of webs gives. -/
def Hom.ringMap : W₁.ring R →ₐ[R] W.ring R := (f.exists_ringMap R).choose

theorem Hom.ringMap_edgeClass (x : W₁.Edge) (p : blockInvariants R (W₁.edge x))
    (hp : p.1 ∈ blockInvariants R (W.edge (f.edge x))) :
    f.ringMap R (W₁.edgeClass R x p) = W.edgeClass R (f.edge x) ⟨p.1, hp⟩ :=
  (f.exists_ringMap R).choose_spec x p hp

end RingMap

/-- The vertices and edges of a web come from two other webs. -/
structure IsGlued (f₁ : W.Hom W₁) (f₂ : W.Hom W₂) : Prop where
  injective₁ : Function.Injective f₁.edge
  injective₂ : Function.Injective f₂.edge
  vertex (a : W.Vertex) :
    (∃ b, f₁.vertex b = a ∧ ∀ i j, W₁.vertex b i = W₁.vertex b j → W.vertex a i = W.vertex a j) ∨
      ∃ b, f₂.vertex b = a ∧ ∀ i j, W₂.vertex b i = W₂.vertex b j → W.vertex a i = W.vertex a j
  edge (x : W.Edge) :
    (∃ y, f₁.edge y = x ∧ ∀ i j, W₁.edge y i = W₁.edge y j → W.edge x i = W.edge x j) ∨
      ∃ y, f₂.edge y = x ∧ ∀ i j, W₂.edge y i = W₂.edge y j → W.edge x i = W.edge x j

section Glued

variable [IsDomain R] [Fintype W.Edge] [Fintype W₁.Edge] [Fintype W₂.Edge] {f₁ : W.Hom W₁}
  {f₂ : W.Hom W₂} (hf : IsGlued f₁ f₂)

include hf

/-- Homomorphisms out of the ring of a glued web agree, if they agree on the rings of the two
webs. -/
theorem IsGlued.hom_ext {φ ψ : W.ring R →ₐ[R] B} (h₁ : ∀ x, φ (f₁.ringMap R x) = ψ (f₁.ringMap R x))
    (h₂ : ∀ x, φ (f₂.ringMap R x) = ψ (f₂.ringMap R x)) : φ = ψ := by
  refine ring_hom_ext fun x p ↦ ?_
  obtain ⟨y, rfl, h⟩ | ⟨y, rfl, h⟩ := hf.edge x
  · have := f₁.ringMap_edgeClass y ⟨p.1, blockInvariants_mono h p.2⟩ p.2
    rw [← this, h₁]
  · have := f₂.ringMap_edgeClass y ⟨p.1, blockInvariants_mono h p.2⟩ p.2
    rw [← this, h₂]

/-- Homomorphisms out of the rings of the two webs that agree on the common edges give one out of
the ring of the glued web. -/
theorem IsGlued.exists_algHom (φ₁ : W₁.ring R →ₐ[R] B) (φ₂ : W₂.ring R →ₐ[R] B)
    (h : ∀ y₁ y₂, f₁.edge y₁ = f₂.edge y₂ → ∀ p h₁ h₂,
      φ₁ (W₁.edgeClass R y₁ ⟨p, h₁⟩) = φ₂ (W₂.edgeClass R y₂ ⟨p, h₂⟩)) :
    ∃ φ : W.ring R →ₐ[R] B, (∀ x, φ (f₁.ringMap R x) = φ₁ x) ∧
      ∀ x, φ (f₂.ringMap R x) = φ₂ x := by
  have key (x : W.Edge) : ∃ ψ : blockInvariants R (W.edge x) →ₐ[R] B,
      (∀ y, f₁.edge y = x → ∀ p hp h₁, ψ ⟨p, hp⟩ = φ₁ (W₁.edgeClass R y ⟨p, h₁⟩)) ∧
        ∀ y, f₂.edge y = x → ∀ p hp h₂, ψ ⟨p, hp⟩ = φ₂ (W₂.edgeClass R y ⟨p, h₂⟩) := by
    obtain ⟨y, rfl, hy⟩ | ⟨y, rfl, hy⟩ := hf.edge x
    · refine ⟨φ₁.comp ((W₁.edgeClass R y).comp (Subalgebra.inclusion (blockInvariants_mono hy))),
        fun y' hy' p hp h₁ ↦ ?_, fun y' hy' p hp h₂ ↦ h _ _ hy'.symm _ _ _⟩
      obtain rfl := hf.injective₁ hy'
      rfl
    · refine ⟨φ₂.comp ((W₂.edgeClass R y).comp (Subalgebra.inclusion (blockInvariants_mono hy))),
        fun y' hy' p hp h₁ ↦ (h _ _ hy' _ _ _).symm, fun y' hy' p hp h₂ ↦ ?_⟩
      obtain rfl := hf.injective₂ hy'
      rfl
  choose ψ hψ₁ hψ₂ using key
  obtain ⟨φ, hφ⟩ := W.exists_algHom ψ fun a p hl hr hp ↦ by
    obtain ⟨b, rfl, hb⟩ | ⟨b, rfl, hb⟩ := hf.vertex a
    · have hp' := blockInvariants_mono hb hp
      rw [hψ₁ _ _ (f₁.left_vertex b).symm p hl (blockInvariants_mono (W₁.vertex_eq_of_left b) hp'),
        hψ₁ _ _ (f₁.right_vertex b).symm p hr (blockInvariants_mono (W₁.vertex_eq_of_right b) hp'),
        W₁.edgeClass_left_eq_right b hp']
    · have hp' := blockInvariants_mono hb hp
      rw [hψ₂ _ _ (f₂.left_vertex b).symm p hl (blockInvariants_mono (W₂.vertex_eq_of_left b) hp'),
        hψ₂ _ _ (f₂.right_vertex b).symm p hr (blockInvariants_mono (W₂.vertex_eq_of_right b) hp'),
        W₂.edgeClass_left_eq_right b hp']
  refine ⟨φ, DFunLike.congr_fun (f := φ.comp (f₁.ringMap R)) (ring_hom_ext fun y p ↦ ?_),
    DFunLike.congr_fun (f := φ.comp (f₂.ringMap R)) (ring_hom_ext fun y p ↦ ?_)⟩
  · have hp := blockInvariants_mono (f₁.edge_eq y) p.2
    rw [AlgHom.comp_apply, f₁.ringMap_edgeClass y p hp, hφ, hψ₁ _ _ rfl p.1 hp p.2]
  · have hp := blockInvariants_mono (f₂.edge_eq y) p.2
    rw [AlgHom.comp_apply, f₂.ringMap_edgeClass y p hp, hφ, hψ₂ _ _ rfl p.1 hp p.2]

/-- **The ring of a glued web** is the tensor product of the rings of the two webs over the
polynomials of the common edges. -/
theorem IsGlued.exists_balancedEquiv {κ T₁ T₂ : Type} [CommRing T₁] [Algebra R T₁] [CommRing T₂]
    [Algebra R T₂] (e₁ : W₁.ring R ≃ₐ[R] T₁) (e₂ : W₂.ring R ≃ₐ[R] T₂) (l : κ → T₁) (r : κ → T₂)
    (hlr : ∀ y, f₁.ringMap R (e₁.symm (l y)) = f₂.ringMap R (e₂.symm (r y)))
    (h : ∀ y₁ y₂, f₁.edge y₁ = f₂.edge y₂ → ∀ p h₁ h₂, ∃ g : MvPolynomial κ R,
      e₁ (W₁.edgeClass R y₁ ⟨p, h₁⟩) = aeval l g ∧ e₂ (W₂.edgeClass R y₂ ⟨p, h₂⟩) = aeval r g) :
    ∃ e : Balanced R l r ≃ₐ[R] W.ring R,
      (∀ x, e (Balanced.left l r (e₁ x)) = f₁.ringMap R x) ∧
        ∀ x, e (Balanced.right l r (e₂ x)) = f₂.ringMap R x := by
  let L := Balanced.left (k := R) l r
  let S := Balanced.right (k := R) l r
  let u₁ : T₁ →ₐ[R] W.ring R := (f₁.ringMap R).comp e₁.symm
  let u₂ : T₂ →ₐ[R] W.ring R := (f₂.ringMap R).comp e₂.symm
  let u := Balanced.lift (U := W.ring R) l r u₁ u₂ hlr
  have hLS : L.comp (aeval l) = S.comp (aeval r) := algHom_ext fun y ↦ by
    simp [L, S, Balanced.left_eq_right]
  obtain ⟨v, hv₁, hv₂⟩ := hf.exists_algHom (L.comp e₁.toAlgHom) (S.comp e₂.toAlgHom)
    fun y₁ y₂ hy p h₁ h₂ ↦ by
      obtain ⟨g, hg₁, hg₂⟩ := h y₁ y₂ hy p h₁ h₂
      exact (congrArg L hg₁).trans ((DFunLike.congr_fun hLS g).trans (congrArg S hg₂).symm)
  have hu₁ (x) : u (L (e₁ x)) = f₁.ringMap R x :=
    (Balanced.lift_left ..).trans (congrArg (f₁.ringMap R) (e₁.symm_apply_apply x))
  have hu₂ (x) : u (S (e₂ x)) = f₂.ringMap R x :=
    (Balanced.lift_right ..).trans (congrArg (f₂.ringMap R) (e₂.symm_apply_apply x))
  refine ⟨.ofAlgHom u v (hf.hom_ext (B := W.ring R) (fun x ↦ (congrArg u (hv₁ x)).trans (hu₁ x))
    fun x ↦ (congrArg u (hv₂ x)).trans (hu₂ x)) (AlgHom.ext fun z ↦ ?_), hu₁, hu₂⟩
  induction z using Balanced.induction with
  | mul x y =>
    obtain ⟨x, rfl⟩ := e₁.surjective x
    obtain ⟨y, rfl⟩ := e₂.surjective y
    rw [map_mul, map_mul]
    exact congrArg₂ (· * ·) ((congrArg v (hu₁ x)).trans (hv₁ x))
      ((congrArg v (hu₂ y)).trans (hv₂ y))
  | add x y hx hy => rw [map_add, map_add, hx, hy]

end Glued

end WebsterWilliamson.Web
