import Canon.Lemmas.Links3.Proofs.Surface.LickorishTwists

/-!
# The twists between neighbouring handles

The twist `levelC k` between the handles `k` and `k + 1` is Lickorish's twist `twistC k` when the
surface of the proofs is identified with the official one in the right way: the loop `a_k` of the
first goes to `a_k b_k⁻¹` and `b_k` to `b_k`, for all handles at once.  When the loops keep their
names instead, the two twists are conjugate (`stabilizerEquiv_levelC`).

## Main results

* `Published3.Links.LickorishTwists.exists_equiv_levelC`
-/

open FreeGroup (of)
open StableMappingClass.Torelli (levelB levelC)

noncomputable section

namespace Published3.Links.LickorishTwists

open SymplecticAction BoundaryAut

variable {g : ℕ}

variable (g) in
/-- The product of the twists about all the curves `b_k`. -/
private def twistAllB : BoundaryAut g :=
  ofImages (fun x => if x.2 = 0 then of x * of (x.1, 1) else of x)
    (fun x => if x.2 = 0 then of x * (of (x.1, 1))⁻¹ else of x)
    (fun x => by by_cases h : x.2 = 0 <;> simp [h])
    (fun x => by by_cases h : x.2 = 0 <;> simp [h])
    (congrArg _ (congrArg _ (funext fun i => by simp [commutatorElement_def, mul_assoc])))

/-- The values of the product on the generators. -/
private theorem twistAllB_of (x : Fin g × Fin 2) :
    (twistAllB g).1 (of x) = if x.2 = 0 then of x * of (x.1, 1) else of x :=
  ofImages_of ..

/-- The twist about `b_k` commutes with the product. -/
private theorem levelB_mul_twistAllB (k : Fin g) :
    stabilizerEquiv g (levelB g k) * twistAllB g = twistAllB g * twistB k := by
  rw [stabilizerEquiv_levelB]
  refine Subtype.ext (MulEquiv.toMonoidHom_injective (FreeGroup.ext_hom _ _ fun ⟨i, j⟩ => ?_))
  have hB (x) : (twistB k).1 (of x) = if x = (k, 0) then of x * of (k, 1) else of x :=
    ofImages_of ..
  change (twistB k).1 ((twistAllB g).1 (of (i, j))) = (twistAllB g).1 ((twistB k).1 (of (i, j)))
  by_cases h : i = k <;> fin_cases j <;> simp [twistAllB_of, hB, h]

/-- The product takes Lickorish's twist to the twist of the level. -/
private theorem levelC_mul_twistAllB (k : Fin (g - 1)) :
    stabilizerEquiv g (levelC g k) * twistAllB g = twistAllB g * twistC k := by
  refine Subtype.ext (MulEquiv.toMonoidHom_injective (FreeGroup.ext_hom _ _ fun ⟨i, j⟩ => ?_))
  have ha := fun i => (stabilizerEquiv_levelC_apply k i).1
  have hb := fun i => (stabilizerEquiv_levelC_apply k i).2
  have hpq := (chain_ne k).symm
  generalize hp : (⟨k, by omega⟩ : Fin g) = p at *
  generalize hq : (⟨k + 1, by omega⟩ : Fin g) = q at *
  have hC (x) : (twistC k).1 (of x) = chainImage k (chainLoop k) x := ofImages_of ..
  change (stabilizerEquiv g (levelC g k)).1 ((twistAllB g).1 (of (i, j))) =
    (twistAllB g).1 ((twistC k).1 (of (i, j)))
  simp only [chainImage, chainLoop, hp, hq] at hC
  by_cases h : i = p
  · subst h
    fin_cases j <;> simp [twistAllB_of, hC, ha, hb, hpq.symm] <;> group
  · by_cases h' : i = q
    · subst h'
      fin_cases j <;> simp [twistAllB_of, hC, ha, hb, hpq] <;> group
    · fin_cases j <;> simp [twistAllB_of, hC, ha, hb, h, h']

/-- **The twists between neighbouring handles agree** for an identification of the two fundamental
groups that takes the boundary to the boundary. -/
theorem exists_equiv_levelC (g : ℕ) : ∃ m : FreeGroup (Fin g ⊕ Fin g) ≃* FreeGroup (Fin g × Fin 2),
    m (Surface.surfaceRelator g) = .mk (FlatConnection.surfaceWord g) ∧
      (∀ (k : Fin g) w, m ((levelB g k).1 w) = (twistB k).1 (m w)) ∧
        ∀ (k : Fin (g - 1)) w, m ((levelC g k).1 w) = (twistC k).1 (m w) := by
  have key (φ : Surface.Johnson.wordStabilizer g) (ψ : BoundaryAut g)
      (h : stabilizerEquiv g φ * twistAllB g = twistAllB g * ψ) (w) :
      (twistAllB g)⁻¹.1 (relabel g (φ.1 w)) = ψ.1 ((twistAllB g)⁻¹.1 (relabel g w)) := by
    rw [← stabilizerEquiv_apply]
    have h' : (twistAllB g)⁻¹ * stabilizerEquiv g φ = ψ * (twistAllB g)⁻¹ := by
      rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← h, mul_inv_cancel_right]
    exact congrArg (fun χ : BoundaryAut g => χ.1 (relabel g w)) h'
  refine ⟨(relabel g).trans (twistAllB g)⁻¹.1, ?_, fun k => key _ _ (levelB_mul_twistAllB k),
    fun k => key _ _ (levelC_mul_twistAllB k)⟩
  exact (congrArg _ relabel_surfaceRelator).trans (twistAllB g)⁻¹.2

end Published3.Links.LickorishTwists

end
