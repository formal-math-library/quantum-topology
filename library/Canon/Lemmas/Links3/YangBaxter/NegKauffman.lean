import Canon.Published3.YangBaxter.KauffmanBraiding

/-!
# Signs of the cup and the cap

* `Published3.KauffmanBraiding.neg D`: the Kauffman braiding with the crossing of `D` and with the
  opposite cup and cap.
-/

open TensorProduct

namespace Published3.KauffmanBraiding

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {q r : Kˣ}

theorem capLeft_neg (π : V ⊗[K] V →ₗ[K] K) : capLeft (-π) = -capLeft π := by
  rw [capLeft, LinearMap.rTensor_neg, LinearMap.comp_neg, capLeft]

theorem capRight_neg (π : V ⊗[K] V →ₗ[K] K) : capRight (-π) = -capRight π := by
  rw [capRight, LinearMap.lTensor_neg, LinearMap.neg_comp, LinearMap.comp_neg, capRight]

/-- The Kauffman braiding with the same crossing and with the opposite cup and cap. -/
noncomputable def neg (D : KauffmanBraiding K V q r) : KauffmanBraiding K V q r where
  crossing := D.crossing
  cup := -D.cup
  cap := -D.cap
  capLeft_cup v := by
    rw [capLeft_neg, TensorProduct.tmul_neg, map_neg, LinearMap.neg_apply, map_neg, neg_neg,
      D.capLeft_cup]
  capRight_cup v := by
    rw [capRight_neg, TensorProduct.neg_tmul, LinearMap.neg_apply, map_neg, neg_neg, D.capRight_cup]
  yang_baxter := D.yang_baxter
  cap_slide := by
    rw [capRight_neg, capLeft_neg, LinearMap.neg_comp, LinearMap.neg_comp, D.cap_slide]
  skein x := by
    rw [LinearMap.neg_apply, neg_smul_neg, D.skein]
  crossing_cup := by
    rw [map_neg, smul_neg, D.crossing_cup]

end Published3.KauffmanBraiding
