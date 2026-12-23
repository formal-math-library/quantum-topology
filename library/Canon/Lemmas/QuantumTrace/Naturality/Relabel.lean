/-
Relabelling the faces and the edges of a labelling of triangles: the induced map of
Chekhov–Fock algebras and its splitting over the faces.
-/
import Canon.Lemmas.QuantumTrace.FaceSplit

/-!
# Relabelling a Chekhov–Fock algebra

Let `side : F → Fin 3 → E` and `side' : F' → Fin 3 → E'` be two labellings of the sides of
finitely many triangles by edges, such that the faces of `side'` are those of `side` re-indexed
through a bijection `τ`, with their sides renumbered cyclically by `r` and their edges
re-indexed through a bijection `σ`.  Then the two edge forms correspond, and there is an algebra
map `Skein.ChekhovFock.relabel` between the Chekhov–Fock algebras that sends the monomial with
exponent `k` to the monomial with exponent `k ∘ σ.symm`.  Split over the faces, it is the
re-indexing of the tensor factors through `τ`, each factor being rotated by the renumbering of
the sides of its face.

## Main definitions

* `Surface.sideRotation side'' hs r`: the permutation of the edges of one triangle with three
  different sides that moves the edge of every side `k` to the edge of the side `k + r`.
* `Skein.ChekhovFock.relabel w side side' σ τ r h`: the relabelling map.

## Main results

* `Surface.edgeForm_comp_symm`: relabelling preserves the edge form.
* `Skein.ChekhovFock.relabel_monomial`: the relabelling map on monomials.
* `Skein.ChekhovFock.faceSplit_relabel`: the splitting of the relabelling map over the faces.
-/

open scoped TensorProduct

namespace Surface

variable {F F' E E' : Type*} [Fintype F] [Fintype F']

/-- **Relabelling preserves the edge form.**  When the faces of `side'` are those of `side`
re-indexed through `τ`, with their sides renumbered cyclically and their edges re-indexed
through `σ`, the edge form of `side'` at two weights transported by `σ` is the edge form of
`side` at the two weights. -/
theorem edgeForm_comp_symm (side : F → Fin 3 → E) (side' : F' → Fin 3 → E') (σ : E ≃ E')
    (τ : F ≃ F') (r : F → Fin 3) (h : ∀ f k, side' (τ f) (k + r f) = σ (side f k))
    (a b : E → ℤ) : edgeForm side' (a ∘ σ.symm) (b ∘ σ.symm) = edgeForm side a b := by
  rw [edgeForm_apply, edgeForm_apply]
  refine Eq.trans (Equiv.sum_comp τ _).symm ?_
  refine Finset.sum_congr rfl fun f _ => ?_
  refine Eq.trans (Equiv.sum_comp (Equiv.addRight (r f)) _).symm ?_
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Equiv.coe_addRight, Function.comp_apply]
  rw [add_right_comm k (r f) 1, h, h, Equiv.symm_apply_apply, Equiv.symm_apply_apply]

variable {E'' : Type*}

/-- The permutation of the edges of one triangle with three different sides that moves the edge
of the side `k` to the edge of the side `k + r`, for every `k`. -/
noncomputable def sideRotation (side'' : Unit → Fin 3 → E'')
    (hs : Function.Bijective (side'' ())) (r : Fin 3) : E'' ≃ E'' :=
  (Equiv.ofBijective (side'' ()) hs).symm.trans
    ((Equiv.addRight r).trans (Equiv.ofBijective (side'' ()) hs))

/-- The rotation of the edges of a triangle moves the edge of the side `k` to that of the side
`k + r`. -/
theorem sideRotation_side (side'' : Unit → Fin 3 → E'') (hs : Function.Bijective (side'' ()))
    (r : Fin 3) (u : Unit) (k : Fin 3) :
    sideRotation side'' hs r (side'' u k) = side'' u (k + r) := by
  have h1 : (Equiv.ofBijective (side'' ()) hs).symm (side'' () k) = k :=
    (Equiv.ofBijective (side'' ()) hs).symm_apply_apply k
  change Equiv.ofBijective (side'' ()) hs
    (Equiv.addRight r ((Equiv.ofBijective (side'' ()) hs).symm (side'' () k))) = _
  rw [h1]
  rfl

/-- The inverse of the rotation of the edges of a triangle moves the edge of the side `k + r`
to that of the side `k`. -/
theorem sideRotation_symm_side (side'' : Unit → Fin 3 → E'')
    (hs : Function.Bijective (side'' ())) (r : Fin 3) (u : Unit) (k : Fin 3) :
    (sideRotation side'' hs r).symm (side'' u (k + r)) = side'' u k := by
  rw [Equiv.symm_apply_eq, sideRotation_side]

end Surface

namespace Skein.ChekhovFock

variable {R : Type*} [CommRing R] {F F' E E' : Type*} [Fintype F] [Fintype F'] (w : Rˣ)
  (side : F → Fin 3 → E) (side' : F' → Fin 3 → E') (σ : E ≃ E') (τ : F ≃ F') (r : F → Fin 3)
  (h : ∀ f k, side' (τ f) (k + r f) = σ (side f k))

/-- The *relabelling map* of Chekhov–Fock algebras.  When the faces of `side'` are those of
`side` re-indexed through `τ`, with their sides renumbered cyclically and their edges re-indexed
through `σ`, it is the algebra map from the Chekhov–Fock algebra of `side` to that of `side'`
which sends the monomial with exponent `k` to the monomial with exponent `k ∘ σ.symm`. -/
noncomputable def relabel : ChekhovFock R w side →ₐ[R] ChekhovFock R w side' :=
  QuantumTorus.lift (fun k : E → ℤ => QuantumTorus.e w (Surface.edgeForm side') (k ∘ σ.symm))
    (fun a b => by
      rw [QuantumTorus.e_mul_e, Surface.edgeForm_comp_symm side side' σ τ r h]
      rfl)
    QuantumTorus.e_zero

/-- The relabelling map sends the monomial with exponent `k` to the monomial with exponent
`k ∘ σ.symm`. -/
theorem relabel_monomial (k : E → ℤ) :
    relabel w side side' σ τ r h (monomial (R := R) w side k) =
      monomial w side' (k ∘ σ.symm) := by
  rw [monomial_eq_e, monomial_eq_e]
  exact QuantumTorus.lift_e _ _ _ k

variable {E'' : Type*} {side'' : Unit → Fin 3 → E''} (hs : Function.Bijective (side'' ()))

/-- The *rotation* of the Chekhov–Fock algebra of one triangle with three different sides: the
relabelling map that moves the edge of every side `k` to the edge of the side `k + r`. -/
noncomputable def rotate (r : Fin 3) : ChekhovFock R w side'' →ₐ[R] ChekhovFock R w side'' :=
  relabel w side'' side'' (Surface.sideRotation side'' hs r) (Equiv.refl Unit) (fun _ => r)
    fun u k => (Surface.sideRotation_side side'' hs r u k).symm

/-- The rotation of the Chekhov–Fock algebra of a triangle on a monomial. -/
theorem rotate_monomial (r : Fin 3) (k : E'' → ℤ) :
    rotate w hs r (monomial (R := R) w side'' k) =
      monomial w side'' (k ∘ (Surface.sideRotation side'' hs r).symm) :=
  relabel_monomial w side'' side'' _ _ _ _ k

include h in
omit [Fintype F] [Fintype F'] in
/-- The weight induced through the face `τ f` by a weight transported by `σ` is the weight
induced through `f`, rotated by the renumbering of the sides of `f`. -/
theorem facePullback_comp_symm (k : E → ℤ) (f : F) :
    Surface.facePullback side' side'' (τ f) (k ∘ σ.symm) =
      Surface.facePullback side side'' f k ∘ (Surface.sideRotation side'' hs (r f)).symm := by
  funext e
  obtain ⟨i, rfl⟩ := hs.2 e
  obtain ⟨i, rfl⟩ : ∃ i', i = i' + r f := ⟨i - r f, (sub_add_cancel i (r f)).symm⟩
  rw [Function.comp_apply, Surface.sideRotation_symm_side, Surface.facePullback_side side' hs.1,
    Surface.facePullback_side side hs.1, Function.comp_apply, h, Equiv.symm_apply_apply]

/-- **The splitting of the relabelling map over the faces.**  The splitting of the image of an
element under the relabelling map is the splitting of the element, with every tensor factor
rotated by the renumbering of the sides of its face, and the factors re-indexed through the
bijection of the faces. -/
theorem faceSplit_relabel (x : ChekhovFock R w side) :
    faceSplit w side' hs.1 (relabel w side side' σ τ r h x) =
      PiTensorProduct.reindex R (fun _ : F => ChekhovFock R w side'') τ
        (PiTensorProduct.map (fun f : F => (rotate (R := R) w hs (r f)).toLinearMap)
          (faceSplit w side hs.1 x)) := by
  have hlin : (faceSplit (R := R) w side' hs.1).toLinearMap ∘ₗ
        (relabel w side side' σ τ r h).toLinearMap =
      (PiTensorProduct.reindex R (fun _ : F => ChekhovFock R w side'') τ).toLinearMap ∘ₗ
        PiTensorProduct.map (fun f : F => (rotate (R := R) w hs (r f)).toLinearMap) ∘ₗ
          (faceSplit (R := R) w side hs.1).toLinearMap := by
    refine QuantumTorus.linearMap_ext fun k => ?_
    rw [← monomial_eq_e]
    simp only [LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply,
      LinearEquiv.coe_coe]
    rw [relabel_monomial, faceSplit_monomial, faceSplit_monomial, PiTensorProduct.map_tprod,
      PiTensorProduct.reindex_tprod]
    refine congrArg _ (funext fun g => ?_)
    obtain ⟨f, rfl⟩ := τ.surjective g
    rw [Equiv.symm_apply_apply, AlgHom.toLinearMap_apply, rotate_monomial,
      facePullback_comp_symm side side' σ τ r h hs]
  exact LinearMap.congr_fun hlin x

end Skein.ChekhovFock
