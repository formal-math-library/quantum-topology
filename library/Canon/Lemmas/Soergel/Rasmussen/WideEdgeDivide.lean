import Canon.Lemmas.Soergel.Rasmussen.TowerMap
import Canon.Lemmas.Soergel.Rasmussen.TowerSum
import Canon.Lemmas.Soergel.ExtendHomology

/-!
# Dividing by the new variable on a tower over `W[y]`

For a complex `W` of graded bimodules over `n` variables and a list `u` of generators of the
braid group on `n` strands, the letters of `u`, read on `n + 1` strands, do not touch the last
strand. So the divided difference at zero of `W[y]` (removing the constant coefficient and
dividing by `y`) induces on the tower `bsOn (u.map liftGen) W.extend` a map that is a left
inverse of the left multiplication by the new variable
(`Soergel.BimoduleComplex.bsOnMap_divDiff_comp_xl_last`) and commutes with the multiplications
by the old variables on both sides, hence with their operators `θ_p` and `π_p`
(`Soergel.BimoduleComplex.bsOnMap_divDiff_comp_theta_castSucc`,
`Soergel.BimoduleComplex.bsOnMap_divDiff_comp_arcOp_castSucc`).
-/

noncomputable section

namespace Soergel

namespace BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ}

/-- No old generator, read on one more strand, touches the last strand. -/
theorem lo_ne_last_and_hi_ne_last_of_mem_map_liftGen {u : List (Fin (n - 1))}
    {i : Fin (n + 1 - 1)} (h : i ∈ u.map liftGen) :
    lo (n + 1) i ≠ Fin.last n ∧ hi (n + 1) i ≠ Fin.last n := by
  obtain ⟨j, -, rfl⟩ := List.mem_map.mp h
  rw [lo_liftGen, hi_liftGen]
  exact ⟨(Fin.castSucc_lt_last _).ne, (Fin.castSucc_lt_last _).ne⟩

variable (u : List (Fin (n - 1))) (W : BimoduleComplex k n)

/-- On a tower of the old generators over `W[y]`, dividing by the new variable term by term
(the map induced by the divided difference at zero) is a left inverse of the left
multiplication by the new variable. -/
theorem bsOnMap_divDiff_comp_xl_last :
    bsOnMap (u.map liftGen) (Y := W.extend) (Z := W.extend)
        (divDiff (0 : W.carrier →ₗ[k] W.carrier)) ∘ₗ
      (bsOn (u.map liftGen) W.extend).xl (Fin.last n) = LinearMap.id := by
  have hY := bsOn_xl_eq_bsOnMap (u.map liftGen) W.extend (Fin.last n)
    fun i hi => lo_ne_last_and_hi_ne_last_of_mem_map_liftGen hi
  have h : (divDiff (0 : W.carrier →ₗ[k] W.carrier) :
      W.extend.carrier →ₗ[k] W.extend.carrier) ∘ₗ W.extend.xl (Fin.last n) = LinearMap.id := by
    refine LinearMap.ext fun z => ?_
    change divDiff (0 : W.carrier →ₗ[k] W.carrier) (W.extend.xl (Fin.last n) z) = z
    rw [extend_xl_last]
    exact divDiff_zero_mulVar z
  exact (congrArg (LinearMap.comp _) hY).trans ((bsOnMap_comp (u.map liftGen) _ _).symm.trans
    ((congrArg (bsOnMap (u.map liftGen)) h).trans (bsOnMap_id (u.map liftGen))))

/-- Dividing by the new variable commutes with the left multiplications by the old variables
on a tower of the old generators over `W[y]`. -/
theorem bsOnMap_divDiff_xl_castSucc (p : Fin n) (y : (bsOn (u.map liftGen) W.extend).carrier) :
    bsOnMap (u.map liftGen) (Y := W.extend) (Z := W.extend)
        (divDiff (0 : W.carrier →ₗ[k] W.carrier))
        ((bsOn (u.map liftGen) W.extend).xl p.castSucc y) =
      (bsOn (u.map liftGen) W.extend).xl p.castSucc
        (bsOnMap (u.map liftGen) (Y := W.extend) (Z := W.extend)
          (divDiff (0 : W.carrier →ₗ[k] W.carrier)) y) := by
  refine bsOnMap_xl (u.map liftGen) (· ≠ Fin.last n) (fun i hi => ?_) (fun q hq z => ?_)
    p.castSucc (Fin.castSucc_lt_last p).ne y
  · have h := lo_ne_last_and_hi_ne_last_of_mem_map_liftGen hi
    exact ⟨fun _ => h.2, fun _ => h.1⟩
  · obtain ⟨q, rfl⟩ := Fin.exists_castSucc_eq.mpr hq
    rw [extend_xl_castSucc]
    exact divDiff_mapRange (A := 0) (B := 0) (g := W.xl q) (fun v => by simp) z

/-- Dividing by the new variable commutes with the right multiplications by the old variables
on a tower of the old generators over `W[y]`. -/
theorem bsOnMap_divDiff_xr_castSucc (p : Fin n) (y : (bsOn (u.map liftGen) W.extend).carrier) :
    bsOnMap (u.map liftGen) (Y := W.extend) (Z := W.extend)
        (divDiff (0 : W.carrier →ₗ[k] W.carrier))
        ((bsOn (u.map liftGen) W.extend).xr p.castSucc y) =
      (bsOn (u.map liftGen) W.extend).xr p.castSucc
        (bsOnMap (u.map liftGen) (Y := W.extend) (Z := W.extend)
          (divDiff (0 : W.carrier →ₗ[k] W.carrier)) y) := by
  refine bsOnMap_xr (u.map liftGen) p.castSucc (fun z => ?_) y
  rw [extend_xr_castSucc]
  exact divDiff_mapRange (A := 0) (B := 0) (g := W.xr p) (fun v => by simp) z

/-- Dividing by the new variable commutes with the operators `θ_p` of the old variables on a
tower of the old generators over `W[y]`. -/
theorem bsOnMap_divDiff_comp_theta_castSucc (p : Fin n) :
    bsOnMap (u.map liftGen) (Y := W.extend) (Z := W.extend)
        (divDiff (0 : W.carrier →ₗ[k] W.carrier)) ∘ₗ
      (bsOn (u.map liftGen) W.extend).theta p.castSucc =
    (bsOn (u.map liftGen) W.extend).theta p.castSucc ∘ₗ
      bsOnMap (u.map liftGen) (Y := W.extend) (Z := W.extend)
        (divDiff (0 : W.carrier →ₗ[k] W.carrier)) :=
  LinearMap.ext fun y => map_theta _ p.castSucc (bsOnMap_divDiff_xl_castSucc u W p)
    (bsOnMap_divDiff_xr_castSucc u W p) y

/-- Dividing by the new variable commutes with the operators `π_p` of the old variables on a
tower of the old generators over `W[y]`. -/
theorem bsOnMap_divDiff_comp_arcOp_castSucc (N : ℕ) (p : Fin n) :
    bsOnMap (u.map liftGen) (Y := W.extend) (Z := W.extend)
        (divDiff (0 : W.carrier →ₗ[k] W.carrier)) ∘ₗ
      (bsOn (u.map liftGen) W.extend).arcOp N p.castSucc =
    (bsOn (u.map liftGen) W.extend).arcOp N p.castSucc ∘ₗ
      bsOnMap (u.map liftGen) (Y := W.extend) (Z := W.extend)
        (divDiff (0 : W.carrier →ₗ[k] W.carrier)) :=
  LinearMap.ext fun y => map_arcOp _ N p.castSucc (bsOnMap_divDiff_xl_castSucc u W p)
    (bsOnMap_divDiff_xr_castSucc u W p) y

end BimoduleComplex

end Soergel
