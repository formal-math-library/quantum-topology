import Canon.Other.Proofs.Lemmas.Manifold.PeriodicSurface.PowTurn
import Canon.Other.Proofs.Lemmas.Manifold.PeriodicSurface.RotationDiscs

/-!
# The orbit space of a periodic map of a surface

The orbit space of a periodic diffeomorphism of a closed surface is a compact Hausdorff space and
the projection is open. Given rotation discs, the projection is injective near every point off
the orbits of the centres, and each disc, read through the radial winding, is an open disc in the
orbit space.

## Main definitions

* `Canon.orbitSpaceMap f`: the projection to the orbit space;
* `Canon.RotationDiscs.quotientDisc R i`: the image of the `i`-th disc, as a map from the plane.
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon

variable {S : ClosedOrientedManifold 2}

/-- The space of orbits of the powers of `f`. -/
abbrev OrbitSpace (f : S.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.carrier) : Type :=
  Quotient (Equiv.Perm.SameCycle.setoid f.toEquiv)

/-- The projection to the space of orbits. -/
def orbitSpaceMap (f : S.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.carrier) (x : S.carrier) : OrbitSpace f :=
  Quotient.mk (Equiv.Perm.SameCycle.setoid f.toEquiv) x

variable {f : S.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.carrier}

theorem orbitSpaceMap_pow (j : ℕ) (x : S.carrier) :
    orbitSpaceMap f ((f.toEquiv ^ j) x) = orbitSpaceMap f x :=
  (Quotient.sound (⟨(j : ℤ), by rw [zpow_natCast]⟩ :
    Equiv.Perm.SameCycle f.toEquiv x ((f.toEquiv ^ j) x))).symm

theorem orbitSpaceMap_eq_iff (hF : IsOfFinOrder f.toEquiv) {x y : S.carrier} :
    orbitSpaceMap f x = orbitSpaceMap f y ↔ ∃ j : ℕ, (f.toEquiv ^ j) x = y := by
  refine ⟨fun h => ?_, fun ⟨j, hj⟩ => hj ▸ (orbitSpaceMap_pow j x).symm⟩
  obtain ⟨i, hi⟩ : Equiv.Perm.SameCycle f.toEquiv x y := Quotient.exact h
  obtain ⟨l, hl⟩ := hF.mem_powers_iff_mem_zpowers.2 ⟨i, rfl⟩
  exact ⟨l, by rw [show f.toEquiv ^ l = f.toEquiv ^ i from hl]; exact hi⟩

theorem isOpenMap_toEquiv_pow (j : ℕ) : IsOpenMap ⇑(f.toEquiv ^ j) := by
  induction j with
  | zero => exact IsOpenMap.id
  | succ j ih =>
    rw [pow_succ', Equiv.Perm.coe_mul]
    exact f.toHomeomorph.isOpenMap.comp ih

theorem isOpenQuotientMap_orbitSpaceMap (hF : IsOfFinOrder f.toEquiv) :
    IsOpenQuotientMap (orbitSpaceMap f) := by
  refine ⟨Quotient.mk_surjective, continuous_quotient_mk', fun V hV => ?_⟩
  refine isQuotientMap_quotient_mk'.isOpen_preimage.1 ?_
  show IsOpen (orbitSpaceMap f ⁻¹' (orbitSpaceMap f '' V))
  rw [show orbitSpaceMap f ⁻¹' (orbitSpaceMap f '' V) = ⋃ j : ℕ, ⇑(f.toEquiv ^ j) '' V by
    ext y
    simp only [mem_preimage, mem_image, mem_iUnion, orbitSpaceMap_eq_iff hF]
    exact ⟨fun ⟨x, hx, j, hj⟩ => ⟨j, x, hx, hj⟩, fun ⟨j, x, hx, hj⟩ => ⟨x, hx, j, hj⟩⟩]
  exact isOpen_iUnion fun j => isOpenMap_toEquiv_pow j V hV

theorem t2Space_orbitSpace (hF : IsOfFinOrder f.toEquiv) : T2Space (OrbitSpace f) := by
  rw [t2Space_iff_of_isOpenQuotientMap (isOpenQuotientMap_orbitSpaceMap hF),
    show {q : S.carrier × S.carrier | orbitSpaceMap f q.1 = orbitSpaceMap f q.2} =
      ⋃ j ∈ Finset.range (orderOf f.toEquiv), {q | (f.toEquiv ^ j) q.1 = q.2} by
      ext q
      simp only [mem_ofPred_eq, mem_iUnion₂, orbitSpaceMap_eq_iff hF, Finset.mem_range]
      exact ⟨fun ⟨j, hj⟩ => ⟨j % orderOf f.toEquiv, Nat.mod_lt _ (orderOf_pos_iff.2 hF),
        by rwa [pow_mod_orderOf]⟩, fun ⟨j, _, hj⟩ => ⟨j, hj⟩⟩]
  exact isClosed_biUnion_finset fun j _ =>
    isClosed_eq ((contMDiff_toEquiv_pow j).continuous.comp continuous_fst) continuous_snd

namespace IsRotationDisc

variable {φ : ℂ → S.carrier} {p k : ℕ} {r : ℤ} (h : IsRotationDisc f φ p k r)
include h

/-- Two points of a disc have the same orbit exactly when their windings agree. -/
theorem orbitSpaceMap_eq_iff_powTurn_eq (hF : IsOfFinOrder f.toEquiv) {z w : ℂ} :
    orbitSpaceMap f (φ z) = orbitSpaceMap f (φ w) ↔ powTurn p z = powTurn p w := by
  rw [orbitSpaceMap_eq_iff hF, powTurn_eq_powTurn_iff h.p_pos h.isPrimitiveRoot]
  constructor
  · rintro ⟨j, hj⟩
    obtain ⟨i, rfl⟩ := h.dvd_of_apply_eq hj
    rw [h.apply_mul_eq] at hj
    exact ⟨i, (h.isPositiveDiscChart.isOpenEmbedding.injective hj).symm⟩
  · rintro ⟨i, rfl⟩
    exact ⟨k * i, h.apply_mul_eq i z⟩

end IsRotationDisc

namespace RotationDiscs

variable (R : RotationDiscs f)

theorem pow_mem_centres {j : ℕ} {x : S.carrier} (hx : x ∈ R.centres) :
    (f.toEquiv ^ j) x ∈ R.centres := by
  obtain ⟨i, l, rfl⟩ := mem_centres.1 hx
  exact mem_centres.2 ⟨i, j + l, by rw [pow_add]; rfl⟩

theorem mem_centres_of_pow_mem (hF : IsOfFinOrder f.toEquiv) {j : ℕ} {x : S.carrier}
    (hx : (f.toEquiv ^ j) x ∈ R.centres) : x ∈ R.centres := by
  obtain ⟨l, hl⟩ := (orbitSpaceMap_eq_iff hF).1 (orbitSpaceMap_pow (f := f) j x)
  exact hl ▸ R.pow_mem_centres hx

theorem finite_centres (hF : IsOfFinOrder f.toEquiv) : R.centres.Finite := by
  refine ((finite_univ (α := Fin R.count)).prod (finite_Iio (orderOf f.toEquiv))).image
    (fun q => (f.toEquiv ^ q.2) (R.disc q.1 0)) |>.subset fun x hx => ?_
  obtain ⟨i, j, rfl⟩ := mem_centres.1 hx
  exact ⟨(i, j % orderOf f.toEquiv), ⟨mem_univ _, Nat.mod_lt _ (orderOf_pos_iff.2 hF)⟩,
    by simp [pow_mod_orderOf]⟩

theorem isOpen_compl_centres (hF : IsOfFinOrder f.toEquiv) : IsOpen R.centresᶜ :=
  (R.finite_centres hF).isClosed.isOpen_compl

/-- Off the orbits of the centres the projection is injective near every point. -/
theorem exists_injOn_orbitSpaceMap [ConnectedSpace S.carrier]
    (hf : IsOrientationPreserving S.orientation S.orientation f) (hF : IsOfFinOrder f.toEquiv)
    {x : S.carrier} (hx : x ∉ R.centres) :
    ∃ N, IsOpen N ∧ x ∈ N ∧ InjOn (orbitSpaceMap f) N := by
  obtain ⟨φ, p, k, r, hd, hφ0, -, hkx, -⟩ :=
    exists_isRotationDisc hf hF x (univ_mem : (univ : Set S.carrier) ∈ 𝓝 x)
  refine ⟨range φ, hd.isPositiveDiscChart.isOpenEmbedding.isOpen_range, ⟨0, hφ0⟩, ?_⟩
  have hk : k = orderOf f.toEquiv := by
    refine le_antisymm (hd.mul_eq ▸ Nat.le_mul_of_pos_right k hd.p_pos) (not_lt.1 fun hlt => ?_)
    obtain ⟨i, l, hl⟩ := R.exists_eq x k hd.k_pos hlt hkx
    exact hx (mem_centres.2 ⟨i, l, hl⟩)
  rintro _ ⟨z, rfl⟩ _ ⟨w, rfl⟩ h
  obtain ⟨j, hj⟩ := (orbitSpaceMap_eq_iff hF).1 h
  obtain ⟨i, rfl⟩ := hd.dvd_of_apply_eq hj
  rwa [hk, pow_mul, pow_orderOf_eq_one, one_pow] at hj

/-- The image of the `i`-th disc, as a map from the plane by the radial winding. -/
def quotientDisc (i : Fin R.count) (w : ℂ) : OrbitSpace f :=
  orbitSpaceMap f (R.disc i (surjInv (surjective_powTurn (R.isRotationDisc i).p_pos) w))

theorem quotientDisc_powTurn (hF : IsOfFinOrder f.toEquiv) (i : Fin R.count) (z : ℂ) :
    R.quotientDisc i (powTurn (R.p i) z) = orbitSpaceMap f (R.disc i z) :=
  ((R.isRotationDisc i).orbitSpaceMap_eq_iff_powTurn_eq hF).2
    (surjInv_eq (surjective_powTurn (R.isRotationDisc i).p_pos) _)

theorem quotientDisc_zero (hF : IsOfFinOrder f.toEquiv) (i : Fin R.count) :
    R.quotientDisc i 0 = orbitSpaceMap f (R.disc i 0) := by
  conv_lhs => rw [← (powTurn_eq_zero_iff (R.isRotationDisc i).p_pos).2 (rfl : (0 : ℂ) = 0)]
  exact R.quotientDisc_powTurn hF i 0

theorem isOpenEmbedding_quotientDisc (hF : IsOfFinOrder f.toEquiv) (i : Fin R.count) :
    IsOpenEmbedding (R.quotientDisc i) := by
  have hq := isQuotientMap_powTurn (R.isRotationDisc i).p_pos
  have hc : R.quotientDisc i ∘ powTurn (R.p i) = orbitSpaceMap f ∘ R.disc i :=
    funext (R.quotientDisc_powTurn hF i)
  refine .of_continuous_injective_isOpenMap ?_ (fun w w' h => ?_) fun V hV => ?_
  · rw [hq.continuous_iff, hc]
    exact (isOpenQuotientMap_orbitSpaceMap hF).continuous.comp
      (R.isRotationDisc i).isPositiveDiscChart.isOpenEmbedding.continuous
  · obtain ⟨z, rfl⟩ := hq.surjective w
    obtain ⟨z', rfl⟩ := hq.surjective w'
    rw [R.quotientDisc_powTurn hF, R.quotientDisc_powTurn hF] at h
    exact ((R.isRotationDisc i).orbitSpaceMap_eq_iff_powTurn_eq hF).1 h
  · rw [← image_preimage_eq V hq.surjective, ← image_comp, hc, image_comp]
    exact (isOpenQuotientMap_orbitSpaceMap hF).isOpenMap _
      ((R.isRotationDisc i).isPositiveDiscChart.isOpenEmbedding.isOpenMap _
        (hV.preimage hq.continuous))

/-- Different discs have different images. -/
theorem eq_of_quotientDisc_eq (hF : IsOfFinOrder f.toEquiv) {i l : Fin R.count} {z w : ℂ}
    (h : R.quotientDisc i z = R.quotientDisc l w) : i = l := by
  by_contra hne
  obtain ⟨j, hj⟩ := (orbitSpaceMap_eq_iff hF).1 h
  exact (R.disjoint hne j).ne_of_mem (mem_image_of_mem _ (mem_range_self _)) (mem_range_self _) hj

/-- Of a disc only the centre lies in the orbits of the centres. -/
theorem disc_mem_centres_iff (hF : IsOfFinOrder f.toEquiv) {i : Fin R.count} {z : ℂ} :
    R.disc i z ∈ R.centres ↔ z = 0 := by
  refine ⟨fun h => ?_, fun h => mem_centres.2 ⟨i, 0, by simp [h]⟩⟩
  obtain ⟨l, j, hj⟩ := mem_centres.1 h
  obtain rfl : l = i := by
    by_contra hne
    exact (R.disjoint hne j).ne_of_mem (mem_image_of_mem _ (mem_range_self _)) (mem_range_self _) hj
  have he : orbitSpaceMap f (R.disc l z) = orbitSpaceMap f (R.disc l 0) := by
    rw [← hj, orbitSpaceMap_pow]
  have := ((R.isRotationDisc l).orbitSpaceMap_eq_iff_powTurn_eq hF).1 he
  rwa [(powTurn_eq_zero_iff (R.isRotationDisc l).p_pos).2 (rfl : (0 : ℂ) = 0),
    powTurn_eq_zero_iff (R.isRotationDisc l).p_pos] at this

/-- A point has the orbit of a point off the centre of a disc only if it lies off the orbits of
the centres. -/
theorem orbitSpaceMap_eq_quotientDisc (hF : IsOfFinOrder f.toEquiv) {i : Fin R.count} {w : ℂ}
    {x : S.carrier} (h : orbitSpaceMap f x = R.quotientDisc i w) :
    x ∈ R.centres ↔ w = 0 := by
  obtain ⟨z, rfl⟩ := surjective_powTurn (R.isRotationDisc i).p_pos w
  rw [R.quotientDisc_powTurn hF] at h
  obtain ⟨j, hj⟩ := (orbitSpaceMap_eq_iff hF).1 h
  rw [powTurn_eq_zero_iff (R.isRotationDisc i).p_pos, ← R.disc_mem_centres_iff hF (i := i), ← hj]
  exact ⟨R.pow_mem_centres, R.mem_centres_of_pow_mem hF⟩

/-- The orbits are those off the centres and those of the centres. -/
theorem exists_orbitSpaceMap_eq (hF : IsOfFinOrder f.toEquiv) (x : S.carrier) :
    x ∉ R.centres ∨ ∃ i, orbitSpaceMap f x = R.quotientDisc i 0 := by
  refine or_iff_not_imp_left.2 fun h => ?_
  obtain ⟨i, j, rfl⟩ := mem_centres.1 (not_not.1 h)
  exact ⟨i, by rw [orbitSpaceMap_pow, R.quotientDisc_zero hF]⟩

end RotationDiscs

end Canon

end
