import Canon.Lemmas.SatakeTheory.Existence.OneLabel.JetPoints

/-!
# Jets and the inclusions of the levels

The jets of order `2 * (N + 1)` act on the lattice ambient of level `N` through their truncations,
compatibly with its inclusion in that of level `N + 1`.

## Main results

* `LanglandsStatement.MatrixRealisation.slotMatrix_mul_discJetMatrix`: the matrices.
* `LanglandsStatement.MatrixRealisation.discJetPoints_act_ambientInclusion`: the points.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Opposite SatakeTheory.OneLabel

namespace SatakeTheory.OneLabel.TruncatedDisc

variable {R : Type u} [CommRing R] {m : ℕ}

theorem coeff_coord_pow_mul {n : ℕ} (hn : n < m) (s : ℕ) (a : TruncatedDisc R m) :
    coeff n (coord R m ^ s * a) = if s ≤ n then coeff (n - s) a else 0 := by
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective a
  change coeff n (AdjoinRoot.mk (Polynomial.X ^ m : Polynomial R) Polynomial.X ^ s * _) = _
  rw [← map_pow, ← map_mul, coeff_mk hn, Polynomial.coeff_X_pow_mul',
    coeff_mk ((Nat.sub_le n s).trans_lt hn)]

end SatakeTheory.OneLabel.TruncatedDisc

namespace LanglandsStatement.MatrixRealisation

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)
  (N : ℕ)

section Matrix

variable {R : Type u} [CommRing R] [Algebra k R] (j : Fin ρ.count)

theorem discJetMatrix_apply (g : DiscJet k H R (2 * N)) (p q : ρ.Slots j N) :
    ρ.discJetMatrix N j g p q = if p.down.2 ≤ q.down.2 then
      TruncatedDisc.coeff (q.down.2.1 - p.down.2.1)
        ((g.factor ^ ((p.down.2.1 : ℤ) - N)).val * g.arc.val.ofConv (ρ.coeff j q.down.1 p.down.1))
      else 0 := by
  have h : ρ.discJetEntry N j g p.down.2 q.down.1 p.down.1 = TruncatedDisc.coord R _ ^ p.down.2.1 *
      ((g.factor ^ ((p.down.2.1 : ℤ) - N)).val *
        g.arc.val.ofConv (ρ.coeff j q.down.1 p.down.1)) := by
    rw [discJetEntry, mul_pow, sub_eq_add_neg, zpow_add, zpow_natCast, Units.val_mul,
      Units.val_pow_eq_pow_val]
    ring
  exact (congrArg _ h).trans (TruncatedDisc.coeff_coord_pow_mul q.down.2.2 _ _)

/-- The matrix of a jet on the new top slots. -/
def discJetTop (g : DiscJet k H R (2 * (N + 1))) : Matrix (Fin (ρ.size j)) (Fin (ρ.size j)) R :=
  (ρ.discJetMatrix (N + 1) j g).submatrix (fun b => ρ.slotInclusion j N (.inr b))
    fun a => ρ.slotInclusion j N (.inr a)

theorem discJetTop_mul_inv (g : DiscJet k H R (2 * (N + 1))) :
    ρ.discJetTop N j g * ρ.discJetTop N j g⁻¹ = 1 := by
  have hinj : Function.Injective fun b => ρ.slotInclusion j N (.inr b) :=
    (ρ.slotInclusion_injective j N).comp Sum.inr_injective
  rw [← Matrix.submatrix_one _ hinj, ← ρ.discJetMatrix_mul_inv (N + 1) j g]
  ext b c
  refine Fintype.sum_of_injective _ hinj _ _ (fun q hq => ?_) fun _ => rfl
  have hq' : q.down.2.1 < 2 * N + 1 := lt_of_le_of_ne (by omega) fun h => hq
    ⟨q.down.1, ULift.ext _ _ (Prod.ext rfl (Fin.ext h.symm))⟩
  exact mul_eq_zero_of_left
    ((ρ.discJetMatrix_apply (N + 1) j g _ q).trans (if_neg hq'.not_ge)) _

/-- The jets keep the new top slots and act on the old ones through their truncations. -/
theorem slotMatrix_mul_discJetMatrix (g : DiscJet k H R (2 * (N + 1))) :
    ∃ (F : Matrix (ρ.Slots j N) (Fin (ρ.size j)) R)
      (D : Matrix (Fin (ρ.size j)) (Fin (ρ.size j)) R), IsUnit D.det ∧
        ρ.slotMatrix j N R * ρ.discJetMatrix (N + 1) j g =
          Matrix.fromBlocks (ρ.discJetMatrix N j (DiscJet.truncate (by omega) g)) F 0 D *
            ρ.slotMatrix j N R := by
  let C := ρ.discJetMatrix (N + 1) j g
  refine ⟨Matrix.of fun p a => C (ρ.slotInclusion j N (.inl p)) (ρ.slotInclusion j N (.inr a)),
    ρ.discJetTop N j g, Matrix.isUnit_det_of_right_inverse (ρ.discJetTop_mul_inv N j g), ?_⟩
  ext x y
  have hl : (ρ.slotMatrix j N R * C) x y = C (ρ.slotInclusion j N x) y := by
    simp [slotMatrix, Matrix.mul_apply]
  rw [hl]
  obtain ⟨a, s, hs⟩ := y
  rcases Nat.eq_zero_or_pos s with rfl | h1
  · refine Eq.trans ?_ (ρ.mul_slotMatrix_bottom N _ j _ x a).symm
    obtain ⟨b, s'⟩ | b := x <;>
      simp [C, discJetMatrix_apply, slotInclusion]
  obtain ⟨z, hz⟩ : ∃ z, ρ.slotInclusion j N z = ⟨a, ⟨s, hs⟩⟩ := by
    rcases Nat.lt_or_ge s (2 * N + 1) with h2 | h2
    · exact ⟨Sum.inl ⟨a, ⟨s - 1, by omega⟩⟩, by simp [slotInclusion]; omega⟩
    · exact ⟨Sum.inr a, by simp [slotInclusion]; omega⟩
  rw [← hz, mul_slotMatrix_slotInclusion]
  obtain ⟨b, s'⟩ | b := x <;> obtain ⟨c, t⟩ | c := z
  · have ht : t.1 - s'.1 < 2 * N := by omega
    simp only [Matrix.fromBlocks_apply₁₁, C, discJetMatrix_apply, slotInclusion, Sum.elim_inl,
      Fin.le_def, add_le_add_iff_right, Nat.add_sub_add_right]
    refine if_congr Iff.rfl ?_ rfl
    rw [← TruncatedDisc.coeff_truncate (show 2 * N ≤ 2 * (N + 1) by omega) ht, map_mul,
      show ((s'.1 + 1 : ℕ) : ℤ) - (N + 1 : ℕ) = s'.1 - N by push_cast; ring]
    refine congrArg (fun u => TruncatedDisc.coeff _ (u * _)) ?_
    exact congrArg Units.val (map_zpow (Units.map (TruncatedDisc.truncate (R := R)
      (show 2 * N ≤ 2 * (N + 1) by omega)).toMonoidHom) g.factor _)
  · rfl
  · simp only [Matrix.fromBlocks_apply₂₁, C, discJetMatrix_apply,
      slotInclusion, Sum.elim_inl, Sum.elim_inr, Fin.le_def]
    rw [if_neg (by omega), Matrix.zero_apply]
  · rfl

end Matrix

section Points

variable {R : CommAlgCat.{u} k} (g : DiscJet k H R (2 * (N + 1)))
  (x : (algSpec (.of k)).obj (op R) ⟶ ρ.latticeAmbient N k)

theorem constantPoint_ambientInclusion :
    (ρ.constantPoint (N + 1) (x ≫ ρ.ambientInclusion N k)).left =
      (ρ.constantPoint N x).left ≫ (ρ.ambientInclusion N R).left := by
  refine (LanglandsSatake.isPullback_ambientProjection ρ (N + 1) R).hom_ext ?_ ?_
  · refine (congrArg Over.Hom.left (ρ.constantPoint_projection (N + 1) _)).trans ?_
    rw [Category.assoc, ← (LanglandsSatake.isPullback_ambientInclusion_projection ρ N R).w]
    refine Eq.trans ?_ (Category.assoc _ _ _)
    exact congrArg (· ≫ (ρ.ambientInclusion N k).left)
      (congrArg Over.Hom.left (ρ.constantPoint_projection N x)).symm
  · rw [constantPoint_hom, Category.assoc, Over.w, constantPoint_hom]

/-- **The inclusions of the levels are equivariant.** -/
theorem discJetPoints_act_ambientInclusion :
    (ρ.discJetPoints (N + 1)).act R g (x ≫ ρ.ambientInclusion N k) =
      (ρ.discJetPoints N).act R (DiscJet.truncate (by omega) g) x ≫ ρ.ambientInclusion N k := by
  rw [discJetPoints_act, discJetPoints_act]
  refine Over.OverMorphism.ext ?_
  refine (congrArg (· ≫ _) (ρ.constantPoint_ambientInclusion N x)).trans ?_
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  exact congrArg ((ρ.constantPoint N x).left ≫ ·) (LanglandsSatake.ambientInclusion_ambientMap ρ N
    (algebraMap k R) _ _ _ _ fun j => ρ.slotMatrix_mul_discJetMatrix N j g)

end Points

end LanglandsStatement.MatrixRealisation

end
