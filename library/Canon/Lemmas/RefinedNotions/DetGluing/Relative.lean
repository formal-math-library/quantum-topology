/-
The determinant line of a surface in terms of orientations of its cochains.
-/
import Canon.Lemmas.RefinedNotions.DetGluing.MayerVietoris
import Canon.Lemmas.StatementNotions.OpenModuli.Orientation.AbsoluteLine
import Canon.Lemmas.StatementNotions.OpenModuli.Orientation.Powers

/-!
# Determinant lines and the cochains of a pair

An element of the determinant line of a pair of spaces `(X, A)` is a multiple of a power of an
orientation of its relative cochains.  Its coordinates are values of orientations of the cochains of
`X` and of `A`.

## Main statements

* `RefinedNotions.DetGluing.apply_eq_of_isRelative`
-/

open AlgebraicTopology DetCohomology Function Module Set StatementNotions.OpenModuli

universe u v

noncomputable section

namespace RefinedNotions.DetGluing

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {A : Set X} {q : C(Y, A)}

/-- The value of a product at bases that are adapted to the exact sequence of a pair. -/
theorem toPair_eq_of_adaptedBases
    (h : IsPairGluing A (∅ : Set Y) (∅ : Set X) (.id X : C(X, X))
      (((ContinuousMap.id X).restrict A).comp q))
    {o : Orientation (relCoboundary A)} {o' : Orientation (relCoboundary (∅ : Set Y))}
    {o'' : Orientation (relCoboundary (∅ : Set X))}
    (H : IsProduct h.extension (relRestrict _ h.mapsTo_right) o.toLine o'.toLine o''.toLine)
    {k l r e : ℕ} (b : AdaptedBases A k l r e)
    {c : Basis (Fin (r + l)) ℤ (relativeCohomology ℤ Y ℤ ∅ 0)}
    (hc : ∀ i, relativeCohomology.map ℤ ℤ 0 q (mapsTo_empty q ∅) (b.part i) = c i)
    (c' : Basis (Fin 0) ℤ (relativeCohomology ℤ Y ℤ ∅ 1)) :
    o''.toPair.1 _ _ b.zero b.one =
      (-1) ^ (e * l) * o.toPair.1 _ _ b.relZero b.relOne * o'.toPair.1 _ _ c c' := by
  have hs := h.isShortExact
  have he : h.extension = relRestrict (.id X) (mapsTo_empty _ A) := h.extension_left
  rw [he] at H hs
  refine Units.ext ((H.baseValue_eq hs (x := b.relZero.map (relH0Equiv _))
    (x' := b.relOne.map (relH1Equiv _)) (y := c.map (relH0Equiv _)) (y' := c'.map (relH1Equiv _))
    (z := b.zero.map (relH0Equiv _)) (z' := b.one.map (relH1Equiv _)) (fun i => ?_) (fun i => ?_)
      (fun i => ?_) (fun i => ?_) fun i => i.elim0).trans ?_)
  · rw [Basis.map_apply, Basis.map_apply, ← b.map_relZero]
    exact (relH0Equiv_map _).symm
  · rw [Basis.map_apply, Basis.map_apply, ← hc, ← b.map_zero,
      relativeCohomology.map_map ℤ ℤ 0 _ _ _ _ _ h.mapsTo_right]
    exact (relH0Equiv_map _).symm
  · rw [Basis.map_apply, Basis.map_apply, ← hc, ← b.connecting_part]
    obtain ⟨m, n, hm, hd, hn⟩ := exists_connecting (b.part (i.castAdd l))
    exact ⟨m, n, (congrArg (relRestrict q (mapsTo_empty q ∅)).φ₀ hm).trans (relH0Equiv_map _).symm,
      hd, hn⟩
  · rw [Basis.map_apply, Basis.map_apply]
    exact (Submodule.mkQ_surjective _ _).imp fun _ hn => ⟨hn, (relH1Equiv_map hn).trans
      (congrArg (relH1Equiv ∅) (b.map_relOne i))⟩
  · simp [Orientation.toPair_apply]

variable {K : Type v} [CommRing K] {d : ℤ}

/-- The coordinates of an element of the determinant line of a pair, in terms of orientations of the
cochains of the two spaces. -/
theorem apply_eq_of_isRelative
    (h : IsPairGluing A (∅ : Set Y) (∅ : Set X) (.id X : C(X, X))
      (((ContinuousMap.id X).restrict A).comp q))
    {o : Orientation (relCoboundary A)} {o' : Orientation (relCoboundary (∅ : Set Y))}
    {o'' : Orientation (relCoboundary (∅ : Set X))}
    (H : IsProduct h.extension (relRestrict _ h.mapsTo_right) o.toLine o'.toLine o''.toLine)
    {s : surfaceLine K d A} {r : K} (hs : surfaceLine.IsRelative s (r • o.toPair.power K d))
    {m n k : ℕ} (x : Basis (Fin m) ℤ (relativeCohomology ℤ X ℤ ∅ 0))
    (x' : Basis (Fin n) ℤ (relativeCohomology ℤ X ℤ ∅ 1))
    (y : Basis (Fin k) ℤ (relativeCohomology ℤ A ℤ ∅ 0))
    {c : Basis (Fin k) ℤ (relativeCohomology ℤ Y ℤ ∅ 0)}
    (hc : ∀ i, relativeCohomology.map ℤ ℤ 0 q (mapsTo_empty q ∅) (y i) = c i)
    (c' : Basis (Fin 0) ℤ (relativeCohomology ℤ Y ℤ ∅ 1)) :
    s.1 _ _ ((x.prod y).reindex finSumFinEquiv) x' =
      r * (((-1) ^ ((finrank ℤ (relativeCohomology ℤ X ℤ A 0) + m) * n) *
        o''.toPair.1 _ _ x x' * o'.toPair.1 _ _ c c') ^ d • 1) := by
  obtain ⟨k', l, r', e, b, hb⟩ := surfaceLine.isRelative_iff.1 hs
  obtain rfl := Fin.equiv_iff_eq.1 ⟨x.indexEquiv b.zero⟩
  obtain rfl := Fin.equiv_iff_eq.1 ⟨x'.indexEquiv b.one⟩
  obtain rfl := Fin.equiv_iff_eq.1 ⟨y.indexEquiv b.part⟩
  obtain ⟨E, rfl⟩ : ∃ E : _ ≃ₗ[ℤ] _, y.map E = c :=
    ⟨y.equiv c (Equiv.refl _), Basis.eq_of_apply_eq fun i => by simp⟩
  have hE : relativeCohomology.map ℤ ℤ 0 q (mapsTo_empty q ∅) = E.toLinearMap :=
    y.ext fun i => (hc i).trans (by simp)
  have key := toPair_eq_of_adaptedBases h H b (c := b.part.map E)
    (fun i => LinearMap.congr_fun hE _) c'
  rw [s.2 _ _ ((b.zero.prod b.part).reindex finSumFinEquiv) _ b.one, hb, unit_det_prod,
    o''.toPair.apply_eq b.zero x b.one, o'.toPair.apply_eq (b.part.map E) _ c' c', unit_det_map,
    unit_det_self, key, finrank_eq_card_basis b.relZero, Fintype.card_fin]
  change _ ^ d • (r * (o.toPair.1 _ _ b.relZero b.relOne ^ d • 1)) = _
  rw [← mul_smul_comm, smul_smul, ← mul_zpow]
  refine congrArg (fun u : ℤˣ => r * (u ^ d • 1)) ?_
  generalize o'.toPair.1 _ _ (b.part.map E) c' = u
  have hn : (-1 : ℤˣ) ^ ((k' + (k' + l)) * n) * (-1) ^ (n * l) * (u * u) = 1 := by
    rw [← pow_add, show (k' + (k' + l)) * n + n * l = 2 * (k' * n + n * l) by ring,
      (even_two_mul _).neg_one_pow, Int.units_mul_self, one_mul]
  rw [mul_one]
  exact (mul_one _).symm.trans ((congrArg (_ * ·) hn.symm).trans (by ac_rfl))

end RefinedNotions.DetGluing
