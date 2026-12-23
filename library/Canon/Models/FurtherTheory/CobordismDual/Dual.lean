/-
The dual of a morphism of dotted cobordisms modulo the local relations.
-/
import Canon.BarNatan.Cob3Dot
import Canon.Lemmas.BarNatan.DottedPlanarUnique
import Canon.Models.FurtherTheory.CobordismDual.Neck

/-!
# The dual of a morphism of dotted cobordisms

The local relations are the same upside down, so every morphism from `O` to `O'` of `Cob³•/l` has
a dual from `O'` to `O`, the combination of the same dotted cobordisms turned upside down.

## Main definitions

* `FurtherTheory.CobordismDual.dualHom`: the dual of a morphism.

## Main results

* `FurtherTheory.CobordismDual.dualHom_homMk`, `FurtherTheory.CobordismDual.dualHom_comp`.
-/

namespace FurtherTheory

namespace CobordismDual

open BarNatan CategoryTheory

variable {k : ℕ} {O O' O'' : Smoothing k} {R : Type} [CommRing R]

/-- A formal combination of dotted cobordisms turned upside down, modulo the local relations. -/
noncomputable def dualFree (R : Type) [CommRing R] (O O' : Smoothing k) :
    (Cob3Dot.freeOf R O ⟶ Cob3Dot.freeOf R O') →ₗ[R] (Cob3Dotl.of R O' ⟶ Cob3Dotl.of R O) :=
  (Finsupp.linearCombination R fun C => Cob3Dotl.homMk R (reflectDot C) :
    (DottedCobordism O O' →₀ R) →ₗ[R] (Cob3Dotl.of R O' ⟶ Cob3Dotl.of R O))

/-- A single dotted cobordism goes to itself upside down. -/
theorem dualFree_freeMk (C : DottedCobordism O O') :
    dualFree R O O' (Cob3Dot.freeMk R C) = Cob3Dotl.homMk R (reflectDot C) :=
  (Finsupp.linearCombination_single R 1 C).trans (one_smul R _)

/-- Formal combinations of one dotted cobordism are composed by stacking. -/
theorem freeMk_comp (C : DottedCobordism O O') (D : DottedCobordism O' O'') :
    Cob3Dot.freeMk R C ≫ Cob3Dot.freeMk R D = Cob3Dot.freeMk R (C.comp D) :=
  ((Free.embedding R (Cob3Dot k)).map_comp (Cob3Dot.homMk C) (Cob3Dot.homMk D)).symm

/-- Additive maps out of the formal combinations are equal when they agree on multiples of dotted
cobordisms. -/
theorem freeHom_ext {M : Type*} [AddCommGroup M]
    {f g : (Cob3Dot.freeOf R O ⟶ Cob3Dot.freeOf R O') →+ M}
    (h : ∀ (C : DottedCobordism O O') (r : R),
      f (r • Cob3Dot.freeMk R C) = g (r • Cob3Dot.freeMk R C)) : f = g :=
  Finsupp.addHom_ext (M := R) (α := DottedCobordism O O') fun C r => by
    have e : (Finsupp.single C r : DottedCobordism O O' →₀ R) = r • Finsupp.single C (1 : R) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [e]
    exact h C r

/-- Turning formal combinations upside down reverses composition. -/
theorem dualFree_comp (a : Cob3Dot.freeOf R O ⟶ Cob3Dot.freeOf R O')
    (b : Cob3Dot.freeOf R O' ⟶ Cob3Dot.freeOf R O'') :
    dualFree R O O'' (a ≫ b) = dualFree R O' O'' b ≫ dualFree R O O' a := by
  let Φ : (Cob3Dot.freeOf R O ⟶ Cob3Dot.freeOf R O') →+
      (Cob3Dot.freeOf R O' ⟶ Cob3Dot.freeOf R O'') →+ (Cob3Dotl.of R O'' ⟶ Cob3Dotl.of R O) :=
    AddMonoidHom.mk' (fun a => AddMonoidHom.mk' (fun b => dualFree R O O'' (a ≫ b)) fun b b' => by
      rw [Preadditive.comp_add, map_add]) fun a a' => by
        ext b
        change dualFree R O O'' ((a + a') ≫ b) = _
        rw [Preadditive.add_comp, map_add]
        rfl
  let Ψ : (Cob3Dot.freeOf R O ⟶ Cob3Dot.freeOf R O') →+
      (Cob3Dot.freeOf R O' ⟶ Cob3Dot.freeOf R O'') →+ (Cob3Dotl.of R O'' ⟶ Cob3Dotl.of R O) :=
    AddMonoidHom.mk' (fun a => AddMonoidHom.mk'
      (fun b => dualFree R O' O'' b ≫ dualFree R O O' a) fun b b' => by
        rw [map_add, Preadditive.add_comp]) fun a a' => by
        ext b
        change _ ≫ dualFree R O O' (a + a') = _
        rw [map_add, Preadditive.comp_add]
        rfl
  have key : Φ = Ψ := freeHom_ext fun C r => freeHom_ext fun D s => by
    change dualFree R O O'' ((r • Cob3Dot.freeMk R C) ≫ (s • Cob3Dot.freeMk R D)) =
      dualFree R O' O'' (s • Cob3Dot.freeMk R D) ≫ dualFree R O O' (r • Cob3Dot.freeMk R C)
    rw [Linear.smul_comp, Linear.comp_smul, freeMk_comp, map_smul, map_smul, map_smul, map_smul,
      dualFree_freeMk, dualFree_freeMk, dualFree_freeMk, reflectDot_comp, ← Cob3Dotl.homMk_comp,
      Linear.smul_comp, Linear.comp_smul, smul_comm]
  exact DFunLike.congr_fun (DFunLike.congr_fun key a) b

/-- The local relations hold upside down. -/
theorem dualFree_eq_zero {x : Cob3Dot.freeOf R O ⟶ Cob3Dot.freeOf R O'}
    (hx : x ∈ dottedGen R O O') : dualFree R O O' x = 0 := by
  rcases hx with ⟨C, hC, rfl⟩ | ⟨C, rfl⟩ | ⟨C, hC, rfl⟩ | ⟨D, rfl⟩
  · rw [dualFree_freeMk]
    exact Cob3Dotl.homMk_eq_zero_of_sphere R (reflectDot C) hC
  · rw [map_sub, dualFree_freeMk, dualFree_freeMk, sub_eq_zero]
    exact Cob3Dotl.homMk_addClosed_zero_one R (reflectDot C)
  · rw [dualFree_freeMk]
    rcases hC with ⟨p, hp⟩ | ⟨c, hc, hc'⟩
    · refine Cob3Dotl.homMk_eq_zero_of_two_le_dots R (reflectDot C) (swapPort O O' p) ?_
      change 1 < C.dots (swapPort O' O (swapPort O O' p))
      rwa [swapPort_swapPort]
    · exact Cob3Dotl.homMk_eq_zero_of_two_le_closed R (reflectDot C) c hc hc'
  · rw [map_sub, map_sub, dualFree_freeMk, dualFree_freeMk, dualFree_freeMk, reflectDot_comp,
      reflectDot_comp, reflectDot_comp, ← Cob3Dotl.homMk_comp, ← Cob3Dotl.homMk_comp,
      ← Cob3Dotl.homMk_comp, homMk_lowNeck, Preadditive.comp_add, add_sub_cancel_left, sub_self]

/-- Formal combinations that are equal modulo the local relations are so upside down. -/
theorem dualFree_eq_of_dottedRel {x y : Cob3Dot.freeOf R O ⟶ Cob3Dot.freeOf R O'}
    (h : dottedRel R k x y) : dualFree R O O' x = dualFree R O O' y := by
  rw [← sub_eq_zero, ← map_sub]
  refine AddSubgroup.closure_induction (p := fun z _ => dualFree R O O' z = 0) ?_ (map_zero _)
    (fun a b _ _ ha hb => by rw [map_add, ha, hb, add_zero])
    (fun a _ ha => by rw [map_neg, ha, neg_zero]) h
  rintro _ ⟨P, P', a, z, b, hz, rfl⟩
  rw [dualFree_comp a (z ≫ b), dualFree_comp z b, dualFree_eq_zero hz, Limits.comp_zero,
    Limits.zero_comp]

/-- The dual of a class of formal combinations, as a map. -/
noncomputable def dualFun (f : Cob3Dotl.of R O ⟶ Cob3Dotl.of R O') :
    Cob3Dotl.of R O' ⟶ Cob3Dotl.of R O :=
  Quot.lift (fun x : Cob3Dot.freeOf R O ⟶ Cob3Dot.freeOf R O' => dualFree R O O' x)
    (fun x y h => dualFree_eq_of_dottedRel (by
      rwa [CategoryTheory.HomRel.compClosure_eq_self] at h)) f

/-- The dual of the class of a formal combination. -/
theorem dualFun_map (x : Cob3Dot.freeOf R O ⟶ Cob3Dot.freeOf R O') :
    dualFun ((Cob3Dotl.quotient R k).map x) = dualFree R O O' x := rfl

/-- Every morphism of `Cob³•/l` is the class of a formal combination. -/
theorem exists_map_eq (f : Cob3Dotl.of R O ⟶ Cob3Dotl.of R O') :
    ∃ x : Cob3Dot.freeOf R O ⟶ Cob3Dot.freeOf R O', (Cob3Dotl.quotient R k).map x = f :=
  (CategoryTheory.Quotient.functor (dottedRel R k)).map_surjective f

/-- **The dual of a morphism** from `O` to `O'` of `Cob³•/l`: the same combination of dotted
cobordisms, each turned upside down. -/
noncomputable def dualHom (O O' : Smoothing k) :
    (Cob3Dotl.of R O ⟶ Cob3Dotl.of R O') →ₗ[R] (Cob3Dotl.of R O' ⟶ Cob3Dotl.of R O) where
  toFun := dualFun
  map_add' f g := by
    obtain ⟨x, rfl⟩ := exists_map_eq f
    obtain ⟨y, rfl⟩ := exists_map_eq g
    rw [dualFun_map, dualFun_map, ← map_add]
    exact congrArg dualFun (Functor.map_add (F := Cob3Dotl.quotient R k)).symm
  map_smul' r f := by
    obtain ⟨x, rfl⟩ := exists_map_eq f
    rw [dualFun_map, RingHom.id_apply, ← map_smul]
    exact congrArg dualFun (Cob3Dotl.map_smul R r x).symm

/-- The dual of a single dotted cobordism is the cobordism upside down. -/
theorem dualHom_homMk (C : DottedCobordism O O') :
    dualHom O O' (Cob3Dotl.homMk R C) = Cob3Dotl.homMk R (reflectDot C) :=
  (dualFun_map (R := R) (Cob3Dot.freeMk R C)).trans (dualFree_freeMk C)

/-- Duality reverses composition. -/
theorem dualHom_comp (f : Cob3Dotl.of R O ⟶ Cob3Dotl.of R O')
    (g : Cob3Dotl.of R O' ⟶ Cob3Dotl.of R O'') :
    dualHom O O'' (f ≫ g) = dualHom O' O'' g ≫ dualHom O O' f := by
  obtain ⟨x, rfl⟩ := exists_map_eq f
  obtain ⟨y, rfl⟩ := exists_map_eq g
  exact dualFree_comp x y

/-- The dual of the dual of a morphism is the morphism. -/
theorem dualHom_dualHom (f : Cob3Dotl.of R O ⟶ Cob3Dotl.of R O') :
    dualHom O' O (dualHom O O' f) = f := by
  refine LinearMap.congr_fun (f := (dualHom O' O).comp (dualHom O O')) (g := LinearMap.id)
    (LinearMap.ext_on (Cob3Dotl.span_range_homMk R O O') ?_) f
  rintro _ ⟨C, rfl⟩
  exact (congrArg _ (dualHom_homMk C)).trans ((dualHom_homMk _).trans
    (congrArg (Cob3Dotl.homMk R) (reflectDot_reflectDot C)))

/-- The dual of an identity is an identity. -/
theorem dualHom_id (O : Smoothing k) : dualHom O O (𝟙 (Cob3Dotl.of R O)) = 𝟙 _ := by
  rw [← Cob3Dotl.homMk_id, dualHom_homMk, reflectDot_id]

end CobordismDual

end FurtherTheory
