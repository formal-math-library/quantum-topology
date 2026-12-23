import Canon.Lemmas.RepresentationTheory.GrothendieckRingClass
import Mathlib.LinearAlgebra.Trace

/-!
# Characters on the Grothendieck ring of real representations

For a monoid `G` and `g : G` the trace of the action of `g` is additive on biproducts and
multiplicative on tensor products, so it defines a ring homomorphism
`FDRep.GrothendieckRing.traceHom g` from the Grothendieck ring of finite-dimensional real
representations to `ℝ`.  We record its value on the class of a representation, the fact that
the class of the trivial representation on `ℝ` is the unit, and the product of two classes as
the class of the tensor product.
-/

open CategoryTheory MonoidalCategory

namespace FDRep.GrothendieckRing

variable {G : Type} [Monoid G]

/-- The trace of the action of `g`, on isomorphism classes of representations; it is
multiplicative since the trace of a tensor product is the product of the traces. -/
noncomputable def traceSkel (g : G) : Skeleton (FDRep ℝ G) →* ℝ where
  toFun := Quotient.lift (fun V : FDRep ℝ G => LinearMap.trace ℝ V (V.ρ g)) fun V W ⟨e⟩ => by
    rw [FDRep.Iso.conj_ρ e g, LinearMap.trace_conj']
  map_one' := by
    change LinearMap.trace ℝ ℝ LinearMap.id = 1
    rw [LinearMap.trace_id, Module.finrank_self, Nat.cast_one]
  map_mul' X Y := by
    obtain ⟨V, rfl⟩ : ∃ V : FDRep ℝ G, toSkeleton V = X := ⟨X.out, Quotient.out_eq X⟩
    obtain ⟨W, rfl⟩ : ∃ W : FDRep ℝ G, toSkeleton W = Y := ⟨Y.out, Quotient.out_eq Y⟩
    rw [← Skeleton.toSkeleton_tensorObj]
    exact LinearMap.trace_tensorProduct' (V.ρ g) (W.ρ g)

/-- The character at `g` as a ring homomorphism on the Grothendieck ring: it is well defined
because the trace is additive on biproducts. -/
noncomputable def traceHom (g : G) : GrothendieckRing G →+* ℝ :=
  Ideal.Quotient.lift _ (FreeAbelianGroup.liftMonoid (traceSkel g)) fun x hx => by
    refine (Ideal.span_le (I := RingHom.ker (FreeAbelianGroup.liftMonoid (traceSkel g)))).2 ?_ hx
    rintro _ ⟨V₁, V₂, b, ⟨hb⟩, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker]
    simp only [map_sub, FreeAbelianGroup.liftMonoid_coe, FreeAbelianGroup.lift_apply_of]
    change LinearMap.trace ℝ b.pt (b.pt.ρ g) - LinearMap.trace ℝ V₁ (V₁.ρ g) -
      LinearMap.trace ℝ V₂ (V₂.ρ g) = 0
    have e := GrothendieckRing.equivProdOfBilimit b hb
    have h : b.pt.ρ g = e.toLinearEquiv.symm.conj (Representation.prod V₁.ρ V₂.ρ g) := by
      refine LinearMap.ext fun x => ?_
      rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_symm]
      exact (e.toLinearEquiv.symm_apply_eq.2
        (LinearMap.congr_fun (e.isIntertwining' g) x).symm).symm
    rw [h, LinearMap.trace_conj']
    change LinearMap.trace ℝ (V₁ × V₂) ((V₁.ρ g).prodMap (V₂.ρ g)) - _ - _ = 0
    rw [LinearMap.trace_prodMap']
    ring

/-- The character at `g` of the class of `V` is the trace of the action of `g` on `V`. -/
theorem traceHom_of (g : G) (V : FDRep ℝ G) :
    traceHom g (GrothendieckRing.of V) = LinearMap.trace ℝ V (V.ρ g) := by
  erw [Ideal.Quotient.lift_mk, FreeAbelianGroup.liftMonoid_coe, FreeAbelianGroup.lift_apply_of]
  all_goals rfl

/-- The character at `g` of the class of a representation `ρ` on `W` is the trace of `ρ g`. -/
theorem traceHom_of_of (g : G) {W : Type} [AddCommGroup W] [Module ℝ W] [Module.Finite ℝ W]
    (ρ : Representation ℝ G W) :
    traceHom g (GrothendieckRing.of (FDRep.of ρ)) = LinearMap.trace ℝ W (ρ g) :=
  traceHom_of g _

/-- The trace of a homothety of the real line is its ratio. -/
theorem trace_smul_id (c : ℝ) : LinearMap.trace ℝ ℝ (c • LinearMap.id) = c := by
  rw [map_smul, LinearMap.trace_id, Module.finrank_self, Nat.cast_one, smul_eq_mul, mul_one]

/-- The class of the trivial representation on `ℝ` is the unit of the Grothendieck ring. -/
theorem of_trivial_eq_one :
    GrothendieckRing.of (FDRep.of (Representation.trivial ℝ G ℝ)) = 1 := by
  have e : FDRep.of (Representation.trivial ℝ G ℝ) ≅ 𝟙_ (FDRep ℝ G) :=
    Action.mkIso (Iso.refl _) fun g => rfl
  rw [GrothendieckRing.of, congr_toSkeleton_of_iso e, ← Skeleton.one_eq,
    FreeAbelianGroup.of_one, map_one]

/-- The product of two classes is the class of the tensor product. -/
theorem of_mul_of (V W : FDRep ℝ G) :
    GrothendieckRing.of V * GrothendieckRing.of W = GrothendieckRing.of (V ⊗ W) := by
  rw [GrothendieckRing.of, GrothendieckRing.of, ← map_mul, FreeAbelianGroup.of_mul_of,
    ← Skeleton.toSkeleton_tensorObj]
  rfl

end FDRep.GrothendieckRing
