/-
The exchange of the two middle factors of four.
-/
import Canon.Lemmas.VonNeumann.SpatialTensor.Assoc
import Canon.Lemmas.VonNeumann.SpatialTensor.Swap

/-!
# The exchange of the middle factors

Of two tensor products `M ⊗̄ N` and `M' ⊗̄ N'`, the tensor product is that of `M ⊗̄ M'` and
`N ⊗̄ N'`: brackets moved, and `N` exchanged with `M'`.

## Main results

* `VonNeumannAlgebra.exists_middleExchange`: the homomorphism, with its values on the four
  factors.
-/

universe u

noncomputable section

namespace VonNeumannAlgebra

variable {H K H' K' : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
  [NormedAddCommGroup K'] [InnerProductSpace ℂ K'] [CompleteSpace K']

/-- The exchange of two factors takes `x ⊗ 1` to `1 ⊗ x`. -/
private theorem exchangeHom_onElement_left {M : VonNeumannAlgebra H} {N : VonNeumannAlgebra K}
    (x : Element M) : (exchangeHom M N).onElement (leftElement N x) = rightElement N x :=
  exchangeHom_leftFactor x

/-- The exchange of two factors takes `1 ⊗ y` to `y ⊗ 1`. -/
private theorem exchangeHom_onElement_right {M : VonNeumannAlgebra H} {N : VonNeumannAlgebra K}
    (y : Element N) : (exchangeHom M N).onElement (rightElement M y) = leftElement M y :=
  exchangeHom_rightFactor y

/-- What exchanging the middle factors of four does to them. -/
private def ExchangesMiddle (M : VonNeumannAlgebra H) (N : VonNeumannAlgebra K)
    (M' : VonNeumannAlgebra H') (N' : VonNeumannAlgebra K')
    (Φ : NormalStarAlgHom (spatialTensor (spatialTensor M N) (spatialTensor M' N'))
      (spatialTensor (spatialTensor M M') (spatialTensor N N'))) : Prop :=
  (∀ x, Φ.onElement (leftElement _ (leftElement N x)) = leftElement _ (leftElement M' x)) ∧
    (∀ y, Φ.onElement (leftElement _ (rightElement M y)) = rightElement _ (leftElement N' y)) ∧
    (∀ x, Φ.onElement (rightElement _ (leftElement N' x)) = leftElement _ (rightElement M x)) ∧
    ∀ y, Φ.onElement (rightElement _ (rightElement M' y)) = rightElement _ (rightElement N y)

open NormalStarAlgHom in
private theorem exists_exchangesMiddle (M : VonNeumannAlgebra H) (N : VonNeumannAlgebra K)
    (M' : VonNeumannAlgebra H') (N' : VonNeumannAlgebra K') :
    ∃ Φ, ExchangesMiddle M N M' N' Φ := by
  obtain ⟨a, -, hal, ham, har⟩ := exists_movesBrackets M N (spatialTensor M' N')
  obtain ⟨b, hb, hbl, hbm, hbr⟩ := exists_movesBrackets N M' N'
  obtain ⟨c, -, hcl, hcm, hcr⟩ := exists_movesBrackets M' N N'
  obtain ⟨d, hd, hdl, hdm, hdr⟩ := exists_movesBrackets M M' (spatialTensor N N')
  obtain ⟨b', hb', -⟩ := b.exists_onElement_inverse hb
  obtain ⟨d', hd', -⟩ := d.exists_onElement_inverse hd
  obtain ⟨e, hel, her⟩ := exists_isTensorHom (exchangeHom N M') (.id N')
  obtain ⟨f, hfl, hfr⟩ := exists_isTensorHom (.id M) (c.comp (e.comp b'))
  exact ⟨d'.comp (f.comp a),
    fun x => onElement_comp (onElement_comp (hal x)
      ((hfl x).trans (congrArg (leftElement _) (onElement_id x)))) (hd' _ _ (hdl x)),
    fun y => onElement_comp (onElement_comp (ham y) ((hfr _).trans (congrArg (rightElement M)
      (onElement_comp (onElement_comp (hb' _ _ (hbl y)) ((hel _).trans
        (congrArg (leftElement N') (exchangeHom_onElement_left y)))) (hcm y)))))
      (hd' _ _ (hdr _)),
    fun x => onElement_comp (onElement_comp (har _) ((hfr _).trans (congrArg (rightElement M)
      (onElement_comp (onElement_comp (hb' _ _ (hbm x)) ((hel _).trans
        (congrArg (leftElement N') (exchangeHom_onElement_right x)))) (hcl x)))))
      (hd' _ _ (hdm _)),
    fun y => onElement_comp (onElement_comp (har _) ((hfr _).trans (congrArg (rightElement M)
      (onElement_comp (onElement_comp (hb' _ _ (hbr y)) ((her y).trans
        (congrArg (rightElement _) (onElement_id y)))) (hcr y))))) (hd' _ _ (hdr _))⟩

/-- **The middle factors of four can be exchanged.** -/
theorem exists_middleExchange (M : VonNeumannAlgebra H) (N : VonNeumannAlgebra K)
    (M' : VonNeumannAlgebra H') (N' : VonNeumannAlgebra K') :
    ∃ Φ : NormalStarAlgHom (spatialTensor (spatialTensor M N) (spatialTensor M' N'))
        (spatialTensor (spatialTensor M M') (spatialTensor N N')),
      (∀ x, Φ (leftFactor _ (leftFactor N x)) = leftFactor _ (leftFactor M' x)) ∧
      (∀ y, Φ (leftFactor _ (rightFactor M y)) = rightFactor _ (leftFactor N' y)) ∧
      (∀ x, Φ (rightFactor _ (leftFactor N' x)) = leftFactor _ (rightFactor M x)) ∧
      ∀ y, Φ (rightFactor _ (rightFactor M' y)) = rightFactor _ (rightFactor N y) :=
  exists_exchangesMiddle M N M' N'

end VonNeumannAlgebra
