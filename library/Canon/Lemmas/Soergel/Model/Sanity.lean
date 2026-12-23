/-
Tests for twisted direct sums of complexes of graded bimodules.
-/
import Canon.Lemmas.Soergel.Model
import Canon.Soergel.Rouquier
import Canon.Lemmas.Soergel.Model.TwistMap.Sanity

/-!
# Tests for twisted direct sums

A twisted direct sum is the cone of its twisting map, with the second term as a subcomplex; the
multiplication map of the crossing gives one whose differential is not zero.
-/

noncomputable section

namespace Soergel.BimoduleComplex.TwistSanity

open MvPolynomial FurtherTheory.SoergelTwist

variable {k : Type} [CommRing k] {n : ℕ} {M N : BimoduleComplex k n}

/-- The twisted direct sum is the cone of the map. -/
theorem twist_eq_cone (φ : TwistMap M N) (hf : M.IsHom N 1 φ.toFun)
    (hd : N.d ∘ₗ φ.toFun + φ.toFun ∘ₗ M.d = 0) :
    twist M N φ = cone M N φ.toFun hf hd :=
  rfl

/-- A twisting map is a chain map into the second complex shifted down by one. -/
theorem chainMap_shift (φ : TwistMap M N) (m : M.carrier) :
    shiftIn 0 (-1) N (φ.toFun (M.d m)) =
      (shift 0 (-1) N).d (shiftIn 0 (-1) N (φ.toFun m)) := by
  rw [shift_d_apply, shiftOut_shiftIn]
  congr 1
  simpa [eq_neg_iff_add_eq_zero] using φ.anti m

/-- In the twisted direct sum the second term is a subcomplex and the first the quotient. -/
theorem d_inr (φ : TwistMap M N) (x : N.carrier) :
    (twist M N φ).d (twist.inr x) = twist.inr (N.d x) ∧
      twist.fst ((twist M N φ).d (twist.inr x)) = 0 := by
  refine ⟨twist.ext ?_ ?_, ?_⟩
  · simp [twist.fst_d]
  · simp [twist.snd_d]
  · simp [twist.fst_d]

/-- The zero map twists a direct sum into itself. -/
theorem exists_zero :
    ∃ φ : TwistMap M N, φ.toFun = 0 ∧ (twist M N φ).d = M.d.prodMap N.d := by
  refine ⟨⟨0, IsBimodHom.zero M N 0 1, fun m => by simp⟩, rfl, ?_⟩
  exact LinearMap.ext fun u => Prod.ext rfl (zero_add _)

/-- The multiplication map of a crossing is a twisting map that is not zero. -/
theorem fpMap_ne_zero :
    (fpMap (0 : Fin 2) 1 (regular ℤ 2)).toFun
      (Bfun.inl (ofPoly 1)) ≠ 0 := by
  intro h
  have h' := congrArg (shiftOut (-1) 1 (regular ℤ 2)) h
  simp only [fpMap, LinearMap.coe_comp, Function.comp_apply, LinearMap.add_apply, shiftOut_shiftIn,
    Bfun.fst_inl, Bfun.snd_inl, map_zero, add_zero] at h'
  exact one_ne_zero (α := MvPolynomial (Fin 2) ℤ) (ofPoly.map_eq_zero_iff.1 h')

/-- The twisted sum of a crossing has a differential that is not zero. -/
theorem twist_d_ne_zero : (Fp (0 : Fin 2) 1 (regular ℤ 2)).d ≠ 0 := fun h => by
  have := twist.snd_d (φ := fpMap (0 : Fin 2) 1 (regular ℤ 2)) (twist.inl (Bfun.inl (ofPoly 1)))
  rw [twist.fst_inl, twist.snd_inl, map_zero, add_zero] at this
  refine fpMap_ne_zero (this.symm.trans ?_)
  exact (congrArg twist.snd (LinearMap.congr_fun h _)).trans (map_zero _)

/-- A degree-zero chain map `g` twists `Y[1] ⊕ Z` into its mapping cone, with differential
`(x, y) ↦ (-d x, g x + d y)`. -/
theorem exists_twist_mappingCone {Y Z : BimoduleComplex k n} (g : Y.carrier →ₗ[k] Z.carrier)
    (hg : IsBimodHom Y Z 0 0 g) (hd : ∀ m, g (Y.d m) = Z.d (g m)) :
    ∃ φ : TwistMap (shift 0 (-1) Y) Z, ∀ u : (twist (shift 0 (-1) Y) Z φ).carrier,
      shiftOut 0 (-1) Y (twist.fst ((twist (shift 0 (-1) Y) Z φ).d u)) =
          -Y.d (shiftOut 0 (-1) Y (twist.fst u)) ∧
        twist.snd ((twist (shift 0 (-1) Y) Z φ).d u) =
          g (shiftOut 0 (-1) Y (twist.fst u)) + Z.d (twist.snd u) := by
  obtain ⟨φ, hφ⟩ := (TwistMapSanity.exists_shift_down_iff_chainMap Y Z g).2
    ⟨⟨fun i => LinearMap.ext (hg.xl i), fun i => LinearMap.ext (hg.xr i),
      fun a b m hm => by simpa using hg.mem a b m hm⟩, LinearMap.ext hd⟩
  refine ⟨φ, fun u => ⟨?_, ?_⟩⟩
  · rw [twist.fst_d]
    exact shift_down_d Y (twist.fst (φ := φ) u)
  · rw [twist.snd_d, hφ]
    rfl

/-- The twisted direct sum of the identity `Y[1] → Y` is exact. -/
theorem exists_twist_id_exact (Y : BimoduleComplex k n) :
    ∃ φ : TwistMap (shift 0 (-1) Y) Y, φ.toFun = shiftOut 0 (-1) Y ∧
      ∀ u, (twist (shift 0 (-1) Y) Y φ).d u = 0 →
        ∃ v, (twist (shift 0 (-1) Y) Y φ).d v = u := by
  obtain ⟨φ, hφ, h⟩ := TwistMapSanity.exists_id_cone_exact Y
  refine ⟨φ, hφ, fun u hu => ?_⟩
  obtain ⟨x, y, hx, hy⟩ := h (twist.fst u) (twist.snd u)
    ((twist.fst_d u).symm.trans ((congrArg twist.fst hu).trans (map_zero _)))
    ((twist.snd_d u).symm.trans ((congrArg twist.snd hu).trans (map_zero _)))
  exact ⟨(x, y), twist.ext hx hy⟩

end Soergel.BimoduleComplex.TwistSanity

end
