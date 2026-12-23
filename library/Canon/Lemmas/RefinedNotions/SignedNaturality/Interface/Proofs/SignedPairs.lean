/-
Pairs of handlebodies with a Chern class and a class of signs.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.BodyPairs

/-!
# Pairs of handlebodies with signs

Over the integers the complexes of two handlebodies with a common boundary depend on the values of
two classes on the windings that die in both: those of the first Chern class and, modulo two, those
of a class of signs.

## Main definitions

* `RefinedNotions.SignedNaturality.signLabel`: the values of a class modulo two.
* `RefinedNotions.SignedNaturality.SignedPair`: pairs with signs.
* `RefinedNotions.SignedNaturality.signedPairs`: their theory.

## Main results

* `RefinedNotions.SignedNaturality.label_signLabel`: values modulo two on images.
* `RefinedNotions.SignedNaturality.cutLabel_signLabel`,
  `RefinedNotions.SignedNaturality.cutLabel_signLabel_dual`: values modulo two with one more handle.
-/

open Set Bruschlinsky FurtherProofs.FloerNaturality BasedSurface

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {F F' : BasedSurface}

/-- The windings that die in two bodies, with the values of the class `κ` there, modulo two. -/
def signLabel (V X : Body F) (κ : H1 F) : Set ((H1 F →ₗ[ℤ] ℤ) × ℤ) :=
  {z | z.1 ∈ V.windings ⊓ X.windings ∧ z.1 κ ≡ z.2 [ZMOD 2]}

/-- A label, modulo two. -/
def modTwo (Λ : Set ((H1 F →ₗ[ℤ] ℤ) × ℤ)) : Set ((H1 F →ₗ[ℤ] ℤ) × ℤ) :=
  {z | ∃ n, (z.1, n) ∈ Λ ∧ n ≡ z.2 [ZMOD 2]}

/-- The values of a class, modulo two. -/
theorem modTwo_chernLabel (V X : Body F) (κ : H1 F) :
    modTwo (chernLabel V X κ) = signLabel V X κ :=
  ext fun z => ⟨fun ⟨_, ⟨hz, hn⟩, h⟩ => ⟨hz, hn ▸ h⟩, fun ⟨hz, h⟩ => ⟨z.1 κ, ⟨hz, rfl⟩, h⟩⟩

/-- The image of a label modulo two. -/
theorem label_modTwo (g : Diffeo F F') (Λ : Set ((H1 F →ₗ[ℤ] ℤ) × ℤ)) :
    g.label (modTwo Λ) = modTwo (g.label Λ) := by
  ext z
  constructor
  · rintro ⟨x, ⟨n, hn, h⟩, rfl⟩
    exact ⟨n, ⟨_, hn, rfl⟩, h⟩
  · rintro ⟨n, ⟨x, hx, hxz⟩, h⟩
    obtain ⟨hz, rfl⟩ := Prod.ext_iff.1 hxz
    exact ⟨(x.1, z.2), ⟨_, hx, h⟩, Prod.ext hz rfl⟩

/-- A label modulo two with one more handle. -/
theorem cutLabel_modTwo (K : Cut F) (A : Set F) (Λ : Set ((H1 K.base →ₗ[ℤ] ℤ) × ℤ)) :
    K.label A (modTwo Λ) = modTwo (K.label A Λ) :=
  ext fun _ => ⟨fun ⟨L, ⟨n, hn, h⟩, hL⟩ => ⟨n, ⟨L, hn, hL⟩, h⟩,
    fun ⟨n, ⟨L, hn, hL⟩, h⟩ => ⟨L, ⟨n, hn, h⟩, hL⟩⟩

/-- **The values modulo two** on the image of a pair. -/
theorem label_signLabel (g : Diffeo F F') (V X : Body F) (κ : H1 F') :
    g.label (signLabel V X (g.pullback κ)) = signLabel (V.map g.loops) (X.map g.loops) κ := by
  rw [← modTwo_chernLabel, label_modTwo, g.label_chernLabel, modTwo_chernLabel]

/-- **The values modulo two** when the circle of a cut bounds on both sides. -/
theorem cutLabel_signLabel {K : Cut F} {κ : H1 K.base} {κ' : H1 F} (h : K.LiftsClass κ κ')
    {V X : Body K.base} : K.label K.curve.range (signLabel V X κ) =
      signLabel (K.addCut V) (K.addCut X) κ' := by
  rw [← modTwo_chernLabel, cutLabel_modTwo, Cut.label_chernLabel h, modTwo_chernLabel]

/-- **The values modulo two** when the circle of a cut and a dual circle bound. -/
theorem cutLabel_signLabel_dual {K : Cut F} {κ : H1 K.base} {κ' : H1 F} (h : K.LiftsClass κ κ')
    {V X : Body K.base} {e : K.Dual} :
    K.label (K.curve.range ∪ e.curve.range) (signLabel V X κ) =
      signLabel (K.addCut V) (K.addDual e X) κ' := by
  rw [← modTwo_chernLabel, cutLabel_modTwo, Cut.label_chernLabel_dual h, modTwo_chernLabel]

/-- Two handlebodies with the boundary `F`, the values of a first Chern class and those of a class
of signs, modulo two. -/
@[ext]
structure SignedPair (F : BasedSurface) where
  /-- The handlebodies with the values of the Chern class. -/
  chern : BodyPair F
  /-- The windings that die in both, with the values of the class of signs. -/
  sign : Set ((H1 F →ₗ[ℤ] ℤ) × ℤ)
  exists_sign : ∃ κ, sign = signLabel chern.lower chern.upper κ

namespace SignedPair

/-- The handlebodies with the values of a class of signs. -/
def signs (P : SignedPair F) : BodyPair F :=
  { P.chern with
    label := chernLabel P.chern.lower P.chern.upper P.exists_sign.choose
    exists_label := ⟨_, rfl⟩ }

/-- The values modulo two. -/
theorem sign_eq (P : SignedPair F) : P.sign = modTwo P.signs.label :=
  P.exists_sign.choose_spec.trans (modTwo_chernLabel _ _ _).symm

/-- The image of a pair. -/
def move (g : Diffeo F F') (P : SignedPair F) : SignedPair F' where
  chern := P.chern.move g
  sign := g.label P.sign
  exists_sign := by
    obtain ⟨κ, hκ⟩ := (P.signs.move g).exists_label
    exact ⟨κ, by rw [P.sign_eq, label_modTwo, ← modTwo_chernLabel]; exact congrArg modTwo hκ⟩

/-- The pair with one more handle on both sides, over which the circle of the cut bounds. -/
def sum (K : Cut F) (P : SignedPair K.base) : SignedPair F where
  chern := P.chern.sum K
  sign := K.label K.curve.range P.sign
  exists_sign := by
    obtain ⟨κ, hκ⟩ := (P.signs.sum K).exists_label
    exact ⟨κ, by rw [P.sign_eq, cutLabel_modTwo, ← modTwo_chernLabel]; exact congrArg modTwo hκ⟩

/-- The pair with one more handle on both sides, over which the circle of the cut and a dual circle
bound. -/
def bend (K : Cut F) (e : K.Dual) (P : SignedPair K.base) : SignedPair F where
  chern := P.chern.bend K e
  sign := K.label (K.curve.range ∪ e.curve.range) P.sign
  exists_sign := by
    obtain ⟨κ, hκ⟩ := (P.signs.bend K e).exists_label
    exact ⟨κ, by rw [P.sign_eq, cutLabel_modTwo, ← modTwo_chernLabel]; exact congrArg modTwo hκ⟩

end SignedPair

/-- **The theory of pairs of handlebodies** with a Chern class and a class of signs. -/
def signedPairs : PairTheory where
  Pair := SignedPair
  lower P := P.chern.lower
  upper P := P.chern.upper
  exists_system P := bodyPairs.exists_system P.chern
  move := SignedPair.move
  lower_move g P := bodyPairs.lower_move g P.chern
  upper_move g P := bodyPairs.upper_move g P.chern
  move_trans g g' P := SignedPair.ext (bodyPairs.move_trans g g' P.chern) (g.label_trans g')
  move_of_isTrivial g hg P :=
    SignedPair.ext (bodyPairs.move_of_isTrivial g hg P.chern) (Diffeo.label_of_isTrivial hg)
  sum := SignedPair.sum
  bend := SignedPair.bend
  adds_lower_sum K P := bodyPairs.adds_lower_sum K P.chern
  adds_upper_sum K P := bodyPairs.adds_upper_sum K P.chern
  lower_bend K e P := bodyPairs.lower_bend K e P.chern
  adds_upper_bend K e P := bodyPairs.adds_upper_bend K e P.chern
  bend_congr K e e' P h := by
    refine SignedPair.ext (bodyPairs.bend_congr K e e' P.chern h) ?_
    show K.label _ P.sign = K.label _ P.sign
    rw [P.sign_eq, cutLabel_modTwo, cutLabel_modTwo]
    exact congrArg (fun Q => modTwo Q.label) (bodyPairs.bend_congr K e e' P.signs h)
  move_sum {F F' K K' g h} hK P := by
    refine SignedPair.ext (bodyPairs.move_sum hK P.chern) ?_
    show g.label (K.label _ _) = K'.label _ (h.label _)
    rw [hK.label_eq subset_rfl, hK.image_curve]
  move_bend {F F' K K' g h} hK {e e'} he P := by
    refine SignedPair.ext (bodyPairs.move_bend hK he P.chern) ?_
    show g.label (K.label _ _) = K'.label _ (h.label _)
    rw [hK.label_eq subset_union_left, image_union, hK.image_curve, he]
  sum_sum {_ K K' L' L h} hK P := by
    refine SignedPair.ext (bodyPairs.sum_sum hK P.chern) ?_
    show K.label _ (L'.label _ P.sign) = K'.label _ (L.label _ (h.label P.sign))
    simp only [P.sign_eq, cutLabel_modTwo, label_modTwo]
    exact congrArg (fun Q => modTwo Q.label) (bodyPairs.sum_sum hK P.signs)
  bend_sum {_ K K' L' L h} hK {_ _} he P := by
    refine SignedPair.ext (bodyPairs.bend_sum hK he P.chern) ?_
    show K.label _ (L'.label _ P.sign) = K'.label _ (L.label _ (h.label P.sign))
    simp only [P.sign_eq, cutLabel_modTwo, label_modTwo]
    exact congrArg (fun Q => modTwo Q.label) (bodyPairs.bend_sum hK he P.signs)
  bend_bend {_ K K' L' L h} hK {_ _ _ _} he he' hd P := by
    refine SignedPair.ext (bodyPairs.bend_bend hK he he' hd P.chern) ?_
    show K.label _ (L'.label _ P.sign) = K'.label _ (L.label _ (h.label P.sign))
    simp only [P.sign_eq, cutLabel_modTwo, label_modTwo]
    exact congrArg (fun Q => modTwo Q.label) (bodyPairs.bend_bend hK he he' hd P.signs)
  Exchange P Q := P.chern.IsExchange Q.chern ∧ P.sign ⊆ Q.sign
  exchange_refl P := ⟨bodyPairs.exchange_refl P.chern, subset_rfl⟩
  exchange_move g _ _ h := ⟨bodyPairs.exchange_move g h.1, image_mono h.2⟩
  exchange_sum K _ _ h := ⟨bodyPairs.exchange_sum K h.1, Cut.label_mono subset_rfl h.2⟩
  exchange_bend K e _ _ h := ⟨bodyPairs.exchange_bend K e h.1, Cut.label_mono subset_rfl h.2⟩
  exchange_bend_sum K e _ _ h :=
    ⟨bodyPairs.exchange_bend_sum K e h.1, Cut.label_mono subset_union_left h.2⟩

end RefinedNotions.SignedNaturality
