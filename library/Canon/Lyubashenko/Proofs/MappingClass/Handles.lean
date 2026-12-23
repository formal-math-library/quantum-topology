/-
The twists along the handles among automorphisms of a tensor power.
-/
import Canon.Lemmas.TensorCat.FactorizableUnimodular
import Canon.Lyubashenko.Proofs.MappingClass.SegmentLanterns
import Canon.Lyubashenko.Proofs.MappingClass.HandleTwists

/-!
# Twists along the handles

The tensor power of `F`, nested to the left, stands for the handles. A twist that ends at the factor
in position `n` acts on the first `n` factors; on more factors it acts beside the rest.
All the relations of handle twists hold among these automorphisms, except those of a torus with
one hole and of the closed surface.

## Main definitions

* `Lyubashenko.MappingClass.leftPow`: the tensor power.
* `Lyubashenko.MappingClass.tower`: an automorphism of some factors beside the others.
* `Lyubashenko.MappingClass.coendHandles`: the twists.

## Main results

* `Lyubashenko.MappingClass.coendHandles_isHandleTwists`: their relations, in any group in which
  a torus with one hole has its relation.
-/

universe v u

namespace Lyubashenko.MappingClass

open CategoryTheory MonoidalCategory BraidedCategory TensorCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The tensor power, nested to the left. -/
def leftPow (F : C) : ℕ → C
  | 0 => 𝟙_ C
  | n + 1 => leftPow F n ⊗ F

variable {F : C}

/-- The automorphism `x l` of the first `l` factors, beside the others. -/
def tower (x : ∀ n, (End (leftPow F n))ˣ) (l : ℕ) : ∀ g, (End (leftPow F g))ˣ
  | 0 => if l = 0 then x 0 else 1
  | g + 1 => if l = g + 1 then x (g + 1) else onLeft (leftPow F g) F (tower x l g)

variable {x y : ∀ n, (End (leftPow F n))ˣ} {i j l g : ℕ}

theorem tower_self (x : ∀ n, (End (leftPow F n))ˣ) : ∀ n, tower x n n = x n
  | 0 => if_pos rfl
  | _ + 1 => if_pos rfl

theorem tower_succ (x : ∀ n, (End (leftPow F n))ˣ) (h : l ≠ g + 1) :
    tower x l (g + 1) = onLeft (leftPow F g) F (tower x l g) :=
  if_neg h

/-- Families that agree at `l` agree beside further factors. -/
theorem tower_congr (hl : l ≤ g) (h : x l = y l) : tower x l g = tower y l g := by
  induction g, hl using Nat.le_induction with
  | base => rwa [tower_self, tower_self]
  | succ n hn ih => rw [tower_succ x (by omega), tower_succ y (by omega), ih]

/-- A family trivial at `l` is trivial beside further factors. -/
theorem tower_eq_one (hl : l ≤ g) (h : x l = 1) : tower x l g = 1 := by
  induction g, hl using Nat.le_induction with
  | base => rwa [tower_self]
  | succ n hn ih =>
    rw [tower_succ x (by omega), ih]
    exact map_one _

/-- A relation is kept beside further factors. -/
theorem tower_commute (hi : i ≤ j) (hj : j ≤ g) (h : Commute (tower x i j) (y j)) :
    Commute (tower x i g) (tower y j g) := by
  induction g, hj using Nat.le_induction with
  | base => rwa [tower_self]
  | succ n hn ih =>
    rw [tower_succ x (by omega), tower_succ y (by omega)]
    exact ih.map _

/-- A braid relation is kept beside further factors. -/
theorem tower_braids (hi : i ≤ j) (hj : j ≤ g) (h : Braids (tower x i j) (y j)) :
    Braids (tower x i g) (tower y j g) := by
  induction g, hj using Nat.le_induction with
  | base => rwa [tower_self]
  | succ n hn ih =>
    rw [tower_succ x (by omega), tower_succ y (by omega)]
    exact ih.map _

/-- A braid relation of words in the factors is kept beside further factors. -/
theorem braids_of_le (w w' : ∀ n, (End (leftPow F n))ˣ)
    (hw : ∀ n, l ≤ n → w (n + 1) = onLeft (leftPow F n) F (w n))
    (hw' : ∀ n, l ≤ n → w' (n + 1) = onLeft (leftPow F n) F (w' n)) (hl : l ≤ g)
    (h : Braids (w l) (w' l)) : Braids (w g) (w' g) := by
  induction g, hl using Nat.le_induction with
  | base => exact h
  | succ n hn ih =>
    rw [hw n hn, hw' n hn]
    exact ih.map _

section Lift

variable [RigidCategory C] {ι : ∀ L : C, L ⊗ (ᘁL : C) ⟶ F}

/-- Every value of the family acts on the last strand. -/
def IsLift (ι : ∀ L : C, L ⊗ (ᘁL : C) ⟶ F) (x : ∀ n, (End (leftPow F n))ˣ) : Prop :=
  ∀ n, ∃ f : ∀ Y : C, (End (leftPow F n ⊗ Y))ˣ, ActsBy ι f (x (n + 1))

/-- An automorphism beside the last factor acts on its strand. -/
theorem exists_actsBy_tower_of_le (ι : ∀ L : C, L ⊗ (ᘁL : C) ⟶ F)
    (x : ∀ n, (End (leftPow F n))ˣ) (h : l ≤ g) :
    ∃ f : ∀ Y : C, (End (leftPow F g ⊗ Y))ˣ, ActsBy ι f (tower x l (g + 1)) := by
  rw [tower_succ x (by omega)]
  exact ⟨_, ActsBy.onLeft _⟩

/-- What acts on the last strand does so beside further factors. -/
theorem IsLift.exists_actsBy_tower (hx : IsLift ι x) (h : l ≤ g + 1) :
    ∃ f : ∀ Y : C, (End (leftPow F g ⊗ Y))ˣ, ActsBy ι f (tower x l (g + 1)) := by
  rcases h.lt_or_eq with h | rfl
  · exact exists_actsBy_tower_of_le ι x (by omega)
  · rw [tower_self]
    exact hx g

end Lift

/-- The meridians. -/
def meridianAt (N : F ≅ F) : ∀ n, (End (leftPow F n))ˣ
  | 0 => 1
  | n + 1 => onRight (leftPow F n) F (unitOfIso N)

/-- The boundaries of the handles. -/
def boundaryAt (θ : 𝟭 C ≅ 𝟭 C) : ∀ n, (End (leftPow F n))ˣ
  | 0 => 1
  | n + 1 => onRight (leftPow F n) F (twistUnit θ F)

/-- An automorphism of the last factor commutes with those of the others. -/
theorem commute_meridianAt (N : F ≅ F) (x : ∀ n, (End (leftPow F n))ˣ) (h : i < j) :
    Commute (tower x i j) (meridianAt N j) := by
  obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
  rw [tower_succ x (by omega)]
  exact commute_onLeft_onRight _ _

/-- The boundary of the last handle commutes with the automorphisms of the others. -/
theorem commute_boundaryAt (θ : 𝟭 C ≅ 𝟭 C) (x : ∀ n, (End (leftPow F n))ˣ) (h : i < j) :
    Commute (tower x i j) (boundaryAt θ j) := by
  obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
  rw [tower_succ x (by omega)]
  exact commute_onLeft_onRight _ _

variable [RigidCategory C] {ι : ∀ L : C, L ⊗ (ᘁL : C) ⟶ F} {θ : 𝟭 C ≅ 𝟭 C}
  (H : HasStrandTwists θ ι)

/-- The prefixes. -/
noncomputable def prefixAt : ∀ n, (End (leftPow F n))ˣ
  | 0 => 1
  | n + 1 => prefixTwist H (leftPow F n)

/-- The joining curves. -/
noncomputable def joiningAt : ∀ n, (End (leftPow F n))ˣ
  | 0 => 1
  | 1 => 1
  | n + 2 => join H (leftPow F n)

variable [BraidedCategory C]

/-- The segments between the neighbours of a handle. -/
noncomputable def segmentsAt (N : F ≅ F) : ∀ n, (End (leftPow F n))ˣ
  | 0 => 1
  | 1 => 1
  | 2 => 1
  | n + 3 => segment H N (leftPow F n)

/-- The curves round a handle. -/
noncomputable def skipsAt : ∀ n, (End (leftPow F n))ˣ
  | 0 => 1
  | 1 => 1
  | n + 2 => skip H (leftPow F n)

/-- The twists along `g` handles. -/
noncomputable def coendHandles (N M : F ≅ F) (g : ℕ) : HandleData (End (leftPow F g))ˣ where
  d k := tower (meridianAt N) k g
  b k := tower (meridianAt M) k g
  e k := tower (prefixAt H) k g
  a k := tower (joiningAt H) (k + 1) g
  z k := tower (fun n => twistUnit θ (leftPow F n)) k g
  zL k := tower (boundaryAt θ) k g
  s k := tower (segmentsAt H N) (k + 1) g
  γ k := tower (skipsAt H) (k + 1) g

section Relations

omit [BraidedCategory C] in
/-- An automorphism commutes with a later prefix. -/
theorem commute_prefixAt (x : ∀ n, (End (leftPow F n))ˣ) (h : i < j) :
    Commute (tower x i j) (prefixAt H j) := by
  obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
  rw [tower_succ x (by omega)]
  exact commute_onLeft_prefixTwist H _ _

omit [BraidedCategory C] in
/-- What acts on the last strand commutes with the prefix of its handle. -/
theorem IsLift.commute_prefixAt (hx : IsLift ι x) (h : i ≤ j) (hj : 1 ≤ j) :
    Commute (tower x i j) (prefixAt H j) := by
  obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
  obtain ⟨f, hf⟩ := hx.exists_actsBy_tower h
  exact hf.commute_prefixTwist H

omit [BraidedCategory C] in
/-- What acts on the strand before a joining curve commutes with it. -/
theorem commute_joiningAt (hj : 1 ≤ j) (hi : i ≤ j) (hm : i = j → IsLift ι x) :
    Commute (tower x i (j + 1)) (joiningAt H (j + 1)) := by
  obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
  obtain ⟨f, hf⟩ : ∃ f : ∀ Y : C, (End (leftPow F n ⊗ Y))ˣ, ActsBy ι f (tower x i (n + 1)) := by
    rcases hi.lt_or_eq with h | h
    · exact exists_actsBy_tower_of_le ι x (by omega)
    · exact (hm h).exists_actsBy_tower hi
  rw [tower_succ x (by omega)]
  exact hf.commute_join H

omit [BraidedCategory C] [RigidCategory C] in
/-- The twist of a whole block is central. -/
theorem commute_blockAt (θ : 𝟭 C ≅ 𝟭 C) (x : ∀ n, (End (leftPow F n))ˣ) :
    Commute (tower x i j) (twistUnit θ (leftPow F j)) :=
  commute_twistUnit θ _

variable {N : F ≅ F} (hN : ∀ L : C, ι L ≫ N.hom = θ.hom.app L ▷ (ᘁL : C) ≫ ι L)

include hN in
omit [BraidedCategory C] in
theorem isLift_meridianAt : IsLift ι (meridianAt N) := fun _ => ⟨_, actsBy_meridian hN _⟩

omit [BraidedCategory C] in
theorem isLift_prefixAt : IsLift ι (prefixAt H) := fun _ => ⟨_, intertwines_prefixTwist H _⟩

omit [BraidedCategory C] in
theorem isLift_joiningAt : IsLift ι (joiningAt H)
  | 0 => ⟨_, ActsBy.one⟩
  | _ + 1 => ⟨_, actsBy_join H _⟩

variable (hθ : IsRibbon θ)

include hN hθ in
theorem isLift_segmentsAt : IsLift ι (segmentsAt H N)
  | 0 => ⟨_, ActsBy.one⟩
  | 1 => ⟨_, ActsBy.one⟩
  | _ + 2 => ⟨_, actsBy_segment H hN hθ _⟩

theorem isLift_skipsAt : IsLift ι (skipsAt H)
  | 0 => ⟨_, ActsBy.one⟩
  | _ + 1 => ⟨_, actsBy_skip H _⟩

variable (hN' : ∀ L : C, ι L ≫ N.inv = θ.inv.app L ▷ (ᘁL : C) ≫ ι L) {m : F ⊗ F ⟶ F}
  (hm : IsLegMul ι m) {e : F ⟶ 𝟙_ C} (he : ∀ X : C, ι X ≫ e = ε_ (ᘁX : C) X) {Λ : 𝟙_ C ⟶ F}
  (hΛ : IsTwoSidedIntegral m e Λ) (hd : Λ ≫ N.inv ≫ e = 𝟙 (𝟙_ C))
  {M : F ≅ F} (hM : M.hom = insert m (Λ ≫ N.inv))

include hN hθ hm hN' he hΛ hd hM in
/-- **The relations of the twists along the handles**, carried to a group in which the torus
relation holds. -/
theorem coendHandles_isHandleTwists {G : Type*} [Group G] (g : ℕ)
    (φ : (End (leftPow F g))ˣ →* G) (T : HandleData G)
    (hT : T = ⟨fun k => φ ((coendHandles H N M g).d k),
      fun k => φ ((coendHandles H N M g).b k), fun k => φ ((coendHandles H N M g).e k),
      fun k => φ ((coendHandles H N M g).a k), fun k => φ ((coendHandles H N M g).z k),
      fun k => φ ((coendHandles H N M g).zL k), fun k => φ ((coendHandles H N M g).s k),
      fun k => φ ((coendHandles H N M g).γ k)⟩)
    (hsix : ∀ {k}, 1 ≤ k → k ≤ g →
      φ (((coendHandles H N M g).d k * (coendHandles H N M g).b k) ^ 6) =
        φ ((coendHandles H N M g).zL k)) :
    T.IsHandleTwists g := by
  subst hT
  simp only [map_pow, map_mul] at hsix
  have hd0 := isLift_meridianAt hN
  have he0 := isLift_prefixAt H
  have ha0 := isLift_joiningAt H
  have hp := prefixTwist_braids H hθ hN hN' hm he hΛ hd hM
  refine
  { e_one := ?e_one, z_zero := ?z_zero, zL_one := ?zL_one, pow_six := hsix,
    d_d := fun {i j} hi hi' hj hj' => ?d_d, d_e := fun {i j} hi hi' hj hj' => ?d_e,
    d_a := fun {i j} hi hi' hj hj' => ?d_a, d_z := fun {i j} hi hi' hj' => ?d_z,
    d_zL := fun {k} hk hk' => ?d_zL,
    e_e := fun {i j} hi hi' hj hj' => ?e_e, e_a := fun {i j} hi hi' hj hj' => ?e_a,
    e_z := fun {i j} hi hi' hj' => ?e_z, e_zL := fun {k} hk hk' => ?e_zL,
    a_a := fun {i j} hi hi' hj hj' => ?a_a, a_z := fun {i j} hi hi' hj' hij => ?a_z,
    b_b := fun {i j} hi hi' hj hj' hij => ?b_b, b_d := fun {i j} hi hi' hj hj' hij => ?b_d,
    b_e := fun {i j} hi hi' hj hj' hij => ?b_e, b_a := fun {i j} hi hi' hj hj' hij hij' => ?b_a,
    b_z := fun {i j} hi hi' hj' => ?b_z, b_zL := fun {i j} hi hi' hj hj' => ?b_zL,
    s_b := fun {k} hk hk' => ?s_b, s_planar := fun {k} hk hk' => ?s_planar,
    γ_commute := fun {k} hk hk' => ?γ_commute, d_braid := fun {k} hk hk' => ?d_braid,
    e_braid := fun {k} hk hk' => ?e_braid, a_braid := fun {k} hk hk' => ?a_braid,
    a_braid' := fun {k} hk hk' => ?a_braid', s_braid := fun {k} hk hk' => ?s_braid,
    s_braid' := fun {k} hk hk' => ?s_braid', γ_braid := fun {k} hk hk' => ?γ_braid,
    skipSide_braid := fun {k} hk hk' => ?skipSide_braid,
    flipPrefix_braid := fun {k} hk hk' => ?flipPrefix_braid,
    flipSkip_braid := fun {k} hk hk' => ?flipSkip_braid,
    outerPair_braid := fun {k} hk hk' => ?outerPair_braid }
  case e_one =>
    rcases Nat.eq_zero_or_pos g with rfl | hg
    · rfl
    refine congrArg φ (tower_congr hg ?_)
    exact prefixTwist_tensorUnit H hN
  case z_zero =>
    rw [← map_one φ]
    exact congrArg φ (tower_eq_one (Nat.zero_le g)
      (units_ext (IsTwist.app_tensorUnit hθ.1)))
  case zL_one =>
    rcases Nat.eq_zero_or_pos g with rfl | hg
    · rfl
    refine congrArg φ (tower_congr hg (units_ext ?_))
    show (onRight (𝟙_ C) F (twistUnit θ F)).1.asHom = (twistUnit θ (𝟙_ C ⊗ F)).1.asHom
    rw [onRight_val, ← cancel_mono (λ_ F).hom, leftUnitor_naturality]
    exact intertwines_twistUnit θ (λ_ F).hom
  case d_d =>
    rcases lt_trichotomy i j with h | rfl | h
    · exact (tower_commute h.le hj' (commute_meridianAt N _ h)).map φ
    · exact Commute.refl _
    · exact (tower_commute h.le hi' (commute_meridianAt N _ h)).symm.map φ
  case d_e =>
    rcases le_or_gt i j with h | h
    · exact (tower_commute h hj' (hd0.commute_prefixAt H h hj)).map φ
    · exact (tower_commute h.le hi' (commute_meridianAt N _ h)).symm.map φ
  case d_a =>
    rcases le_or_gt i j with h | h
    · exact (tower_commute (by omega) hj' (commute_joiningAt H hj h fun _ => hd0)).map φ
    rcases (Nat.succ_le_of_lt h).lt_or_eq with h | rfl
    · exact (tower_commute h.le hi' (commute_meridianAt N _ h)).symm.map φ
    · obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
      refine (tower_commute le_rfl hi' ?_).symm.map φ
      rw [tower_self]
      exact (actsBy_join H _).commute_meridian H.toIsLegFamily
        (fun _ g => intertwines_joinAt_whiskerLeft H _ g) hN
  case d_z =>
    rcases le_or_gt i j with h | h
    · exact (tower_commute h hj' (commute_blockAt θ _)).map φ
    · exact (tower_commute h.le hi' (commute_meridianAt N _ h)).symm.map φ
  case d_zL =>
    obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
    refine (tower_commute le_rfl hk' ?_).map φ
    rw [tower_self]
    exact (commute_twistUnit θ (unitOfIso N)).map (onRight _ F)
  case e_e =>
    rcases le_or_gt i j with h | h
    · exact (tower_commute h hj' (he0.commute_prefixAt H h hj)).map φ
    · exact (tower_commute h.le hi' (commute_prefixAt H _ h)).symm.map φ
  case e_a =>
    rcases le_or_gt i j with h | h
    · exact (tower_commute (by omega) hj' (commute_joiningAt H hj h fun _ => he0)).map φ
    · exact (tower_commute h hi' (ha0.commute_prefixAt H h hi)).symm.map φ
  case e_z =>
    rcases le_or_gt i j with h | h
    · exact (tower_commute h hj' (commute_blockAt θ _)).map φ
    · exact (tower_commute h.le hi' (commute_prefixAt H _ h)).symm.map φ
  case e_zL =>
    exact (tower_commute (by omega) hk' (commute_prefixAt H _ (Nat.lt_succ_self k))).symm.map φ
  case a_a =>
    rcases lt_trichotomy i j with h | rfl | h
    · exact (tower_commute (by omega) hj' (commute_joiningAt H hj h fun _ => ha0)).map φ
    · exact Commute.refl _
    · exact (tower_commute (by omega) hi' (commute_joiningAt H hi h fun _ => ha0)).symm.map φ
  case a_z =>
    rcases lt_or_ge i j with h | h
    · exact (tower_commute h hj' (commute_blockAt θ _)).map φ
    · exact (tower_commute (by omega) hi'
        (commute_joiningAt H hi h fun e => absurd e hij.symm)).symm.map φ
  case b_b =>
    rcases hij.lt_or_gt with h | h
    · exact (tower_commute h.le hj' (commute_meridianAt M _ h)).map φ
    · exact (tower_commute h.le hi' (commute_meridianAt M _ h)).symm.map φ
  case b_d =>
    rcases hij.lt_or_gt with h | h
    · exact (tower_commute h.le hj' (commute_meridianAt N _ h)).map φ
    · exact (tower_commute h.le hi' (commute_meridianAt M _ h)).symm.map φ
  case b_e =>
    rcases hij.lt_or_gt with h | h
    · exact (tower_commute h.le hj' (commute_prefixAt H _ h)).map φ
    · exact (tower_commute h.le hi' (commute_meridianAt M _ h)).symm.map φ
  case b_a =>
    rcases hij.lt_or_gt with h | h
    · exact (tower_commute (by omega) hj'
        (commute_joiningAt H hj h.le fun e => absurd e hij)).map φ
    · have h : j + 1 < i := by omega
      exact (tower_commute h.le hi' (commute_meridianAt M _ h)).symm.map φ
  case b_z =>
    rcases le_or_gt i j with h | h
    · exact (tower_commute h hj' (commute_blockAt θ _)).map φ
    · exact (tower_commute h.le hi' (commute_meridianAt M _ h)).symm.map φ
  case b_zL =>
    rcases lt_trichotomy i j with h | rfl | h
    · exact (tower_commute h.le hj' (commute_boundaryAt θ _ h)).map φ
    · obtain ⟨n, rfl⟩ : ∃ n, i = n + 1 := ⟨i - 1, by omega⟩
      refine (tower_commute le_rfl hi' ?_).map φ
      rw [tower_self]
      exact (commute_twistUnit θ (unitOfIso M)).map (onRight _ F)
    · exact (tower_commute h.le hi' (commute_meridianAt M _ h)).symm.map φ
  case s_b =>
    obtain ⟨n, rfl⟩ : ∃ n, k = n + 2 := ⟨k - 2, by omega⟩
    refine ((tower_commute (j := n + 3) (by omega) hk' ?_).symm).map φ
    rw [tower_succ _ (by omega), tower_self]
    exact commute_segment_middle H hN hθ _ _
  case s_planar =>
    obtain ⟨n, rfl⟩ : ∃ n, k = n + 2 := ⟨k - 2, by omega⟩
    have hs := isLift_segmentsAt H hN hθ
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact (tower_commute (j := n + 3) le_rfl hk'
        (hs.commute_prefixAt H le_rfl (by omega))).map φ
    · refine ((tower_commute (i := n + 1) (j := n + 3) (by omega) hk' ?_).symm).map φ
      rw [tower_succ _ (by omega), tower_succ _ (by omega), tower_self]
      exact (intertwines_prefixTwist H _).commute_segment H hN hθ
    · refine ((tower_commute (i := n + 2) (j := n + 3) (by omega) hk' ?_).symm).map φ
      rw [tower_succ _ (by omega), tower_self]
      exact commute_segment_join_left H hN hθ _
    · refine ((tower_commute (i := n + 3) (j := n + 3) le_rfl hk' ?_).symm).map φ
      rw [tower_self]
      exact commute_segment_join H hN hθ _
  case γ_commute =>
    obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine ((tower_commute (j := n + 2) (by omega) hk' ?_).symm).map φ
      rw [tower_succ _ (by omega), tower_self]
      exact commute_skip H _ _
    · refine ((tower_commute (j := n + 2) (by omega) hk' ?_).symm).map φ
      rw [tower_succ _ (by omega), tower_self]
      exact commute_skip H _ _
    · refine ((tower_commute (j := n + 2) (by omega) hk' ?_).symm).map φ
      rw [tower_succ _ (by omega), tower_self]
      exact commute_skip H _ _
    · exact (tower_commute (j := n + 2) le_rfl hk'
        ((isLift_skipsAt H).commute_prefixAt H le_rfl (by omega))).map φ
  case d_braid =>
    obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
    refine (tower_braids le_rfl hk' ?_).map φ
    rw [tower_self]
    refine (braids_of_asHom (x := unitOfIso N) (y := unitOfIso M) ?_).map (onRight _ F)
    have h := twist_braid_insert H hθ hN hN' hm he hΛ hd
    rwa [← hM] at h
  case e_braid =>
    obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
    refine (tower_braids le_rfl hk' ?_).map φ
    rw [tower_self]
    exact hp _
  case a_braid =>
    obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
    refine ((tower_braids (j := n + 2) (by omega) hk' ?_).symm).map φ
    rw [tower_succ _ (by omega), tower_self]
    exact (join_braids H hθ hN hN' hm he hΛ hd hM _).symm
  case a_braid' =>
    obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
    refine (tower_braids (j := n + 2) le_rfl hk' ?_).map φ
    rw [tower_self]
    exact join_braids' H hθ hN hN' hm he hΛ hd hM _
  case s_braid =>
    obtain ⟨n, rfl⟩ : ∃ n, k = n + 2 := ⟨k - 2, by omega⟩
    refine ((tower_braids (i := n + 1) (j := n + 3) (by omega) hk' ?_).symm).map φ
    rw [tower_succ _ (by omega), tower_succ _ (by omega), tower_self]
    exact (segment_braids H hθ hN hN' hm he hΛ hd hM _).symm
  case s_braid' =>
    obtain ⟨n, rfl⟩ : ∃ n, k = n + 2 := ⟨k - 2, by omega⟩
    refine (tower_braids (j := n + 3) le_rfl hk' ?_).map φ
    rw [tower_self]
    exact segment_braids' H hθ hN hN' hm he hΛ hd hM _
  case γ_braid =>
    obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
    refine (tower_braids (j := n + 2) le_rfl hk' ?_).map φ
    rw [tower_self]
    exact skip_braids H hθ hN hN' hm he hΛ hd hM _
  case skipSide_braid =>
    obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
    have h := (braids_of_le (fun p => (coendHandles H N M p).skipSide (n + 1))
      (fun p => (coendHandles H N M p).b (n + 1)) (fun p hp => ?_) (fun p hp => ?_) hk' ?_).map φ
    · simpa [HandleData.skipSide] using h
    · simp (disch := omega) [HandleData.skipSide, coendHandles, tower_succ]
      rfl
    · simp (disch := omega) [coendHandles, tower_succ]
      rfl
    · simp (disch := omega) [HandleData.skipSide, coendHandles, tower_succ, tower_self]
      exact skipSideTwist_braids H hθ hN hN' hm he hΛ hd hM _
  case flipPrefix_braid =>
    obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
    have h := (braids_of_le (fun p => (coendHandles H N M p).flipPrefix (n + 1))
      (fun p => (coendHandles H N M p).b (n + 1)) (fun p hp => ?_) (fun p hp => ?_) hk' ?_).map φ
    · simpa [HandleData.flipPrefix] using h
    · simp (disch := omega) [HandleData.flipPrefix, coendHandles, tower_succ]
      rfl
    · simp (disch := omega) [coendHandles, tower_succ]
      rfl
    · simp (disch := omega) [HandleData.flipPrefix, coendHandles, tower_succ, tower_self]
      exact flipPrefixTwist_braids H hθ hN hN' hm he hΛ hd hM _
  case flipSkip_braid =>
    obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
    have h := (braids_of_le (fun p => (coendHandles H N M p).flipSkip (n + 1))
      (fun p => (coendHandles H N M p).b (n + 1)) (fun p hp => ?_) (fun p hp => ?_) hk' ?_).map φ
    · simpa [HandleData.flipSkip, HandleData.skipSide] using h
    · simp (disch := omega) [HandleData.flipSkip, HandleData.skipSide, coendHandles, tower_succ]
      rfl
    · simp (disch := omega) [coendHandles, tower_succ]
      rfl
    · simp (disch := omega) [HandleData.flipSkip, HandleData.skipSide, coendHandles, tower_succ,
        tower_self]
      exact flipSkipTwist_braids H hθ hN hN' hm he hΛ hd hM _
  case outerPair_braid =>
    obtain ⟨n, rfl⟩ : ∃ n, k = n + 2 := ⟨k - 2, by omega⟩
    have h := (braids_of_le (fun p => (coendHandles H N M p).outerPair (n + 2))
      (fun p => (coendHandles H N M p).b (n + 2)) (fun p hp => ?_) (fun p hp => ?_) hk' ?_).map φ
    · simpa [HandleData.outerPair, HandleData.lanternHoles] using h
    · simp (disch := omega) [HandleData.outerPair, HandleData.lanternHoles, coendHandles,
        tower_succ]
      rfl
    · simp (disch := omega) [coendHandles, tower_succ]
      rfl
    · simp (disch := omega) [HandleData.outerPair, HandleData.lanternHoles, coendHandles,
        tower_succ, tower_self]
      exact outerPairTwist_braids H hθ hN hN' hm he hΛ hd hM _

end Relations

end Lyubashenko.MappingClass
