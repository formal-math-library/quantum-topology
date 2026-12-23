import Canon.Lemmas.FurtherNotions.CharacterDual.ExtPeriods
import Canon.Lemmas.FurtherNotions.RotationSymmetry.AndersonRestriction
import Canon.Lemmas.StableHomotopy.FiberVanishing
import Canon.Lemmas.StableHomotopy.PositiveStemCharacter

/-!
# The exact sequence of the Anderson dual

Freed and Hopkins express the universal property of the Anderson dual `Σ^{n+1} I_{ℤ(1)}` in the
short exact sequence (5.17), which for `m = n + 1` reads

`0 → Ext¹ (π_{m-1} B, ℤ(1)) → [B, Σ^m I_{ℤ(1)}] → Hom (π_m B, ℤ(1)) → 0`.

It is the long exact sequence of the fibre sequence `I_{ℤ(1)} → Hℂ → I_{ℂˣ}` of the exponential, as
the classes of maps into `Hℂ` and `I_{ℂˣ}` are the homomorphisms to `ℂ` and the characters.

## Main results

* `SequentialSpectrum.IsAndersonDual.exists_shortExact`
-/

universe u

open CategoryTheory

noncomputable section

namespace SequentialSpectrum

variable {F F' : SequentialSpectrum.{u}} {j k : ℤ}

/-- The group `π_k F` is the kernel `ℤ(1)` of the exponential, every homomorphism `π_k B → ℤ(1)` is
induced by a class of maps `B → F`, and the classes that induce the trivial one are the characters
of `π_j B` modulo the exponentials, naturally in `B`. -/
def HasCharacterSequence (j k : ℤ) (F : SequentialSpectrum.{u}) : Prop :=
  ∃ κ : F.homotopyGroup k →* Multiplicative ℂ, Function.Injective κ ∧
    Set.range κ = {a | Complex.exp a.toAdd = 1} ∧
    (∀ (B : SequentialSpectrum.{u}) (χ : B.homotopyGroup k →* Multiplicative ℂ),
      (∀ b, χ b ∈ {a : Multiplicative ℂ | Complex.exp a.toAdd = 1}) →
        ∃ g : HomotopyClasses B F, κ.comp ((hoHomotopyGroupCommGrp k).map g).hom = χ) ∧
    PresentsKernel Complex.expMonoidHom.toHomUnits j k F κ

namespace HasCharacterSequence

/-- The sequence passes along isomorphisms of the homotopy category. -/
theorem of_iso (h : HasCharacterSequence j k F)
    (i : toHomotopyCategory.obj F' ≅ toHomotopyCategory.obj F) : HasCharacterSequence j k F' := by
  obtain ⟨κ, hκ, hS, h, h'⟩ := h
  refine ⟨κ.comp (homotopyGroupMulEquivOfIso i k).toMonoidHom,
    hκ.comp (homotopyGroupMulEquivOfIso i k).injective,
    ((homotopyGroupMulEquivOfIso i k).surjective.range_comp κ).trans hS, fun B χ hχ => ?_,
    h'.of_iso _ i⟩
  obtain ⟨g, rfl⟩ := h B χ hχ
  refine ⟨g ≫ i.inv, MonoidHom.ext fun b => congrArg κ ?_⟩
  exact (congrArg _ (map_comp_hom_apply (F := hoHomotopyGroupCommGrp k) g i.inv b)).trans
    ((homotopyGroupMulEquivOfIso i k).apply_symm_apply _)

/-- The sequence passes to the suspension. -/
protected theorem suspension (h : HasCharacterSequence j k F) :
    HasCharacterSequence (j + 1) (k + 1) F.suspension := by
  obtain ⟨κ, hκ, hS, h, h'⟩ := h
  exact ⟨_, hκ.comp (F.suspensionHomotopyGroupEquiv k).symm.injective,
    ((F.suspensionHomotopyGroupEquiv k).symm.surjective.range_comp κ).trans hS,
    exists_comp_eq_suspension _ F k κ h, h'.suspension _⟩

/-- The sequence passes back from the suspension. -/
theorem of_suspension (h : HasCharacterSequence (j + 1) (k + 1) F.suspension) :
    HasCharacterSequence j k F := by
  obtain ⟨κ, hκ, hS, h, h'⟩ := h
  exact ⟨_, hκ.comp (F.suspensionHomotopyGroupEquiv k).injective,
    ((F.suspensionHomotopyGroupEquiv k).surjective.range_comp κ).trans hS,
    exists_comp_eq_of_suspension _ F k κ h, h'.of_suspension _⟩

/-- The sequence passes to the integral shifts. -/
theorem shift (h : HasCharacterSequence j k F) (m : ℤ) :
    HasCharacterSequence (j + m) (k + m)
        (SequentialSpectrum.suspension^[m.toNat] (loop^[(-m).toNat] F)) := by
  have hs : ∀ (n : ℕ) (j k : ℤ) (F : SequentialSpectrum.{u}), HasCharacterSequence j k F →
      HasCharacterSequence (j + n) (k + n) (SequentialSpectrum.suspension^[n] F) := by
    intro n
    induction n with
    | zero => exact fun j k F h => by simpa using h
    | succ n ih =>
      intro j k F h
      have h' := (ih j k F h).suspension
      rw [add_assoc, add_assoc] at h'
      rw [Function.iterate_succ_apply']
      exact_mod_cast h'
  have hl : ∀ (n : ℕ) (j k : ℤ) (F : SequentialSpectrum.{u}),
      HasCharacterSequence (j + n) (k + n) F → HasCharacterSequence j k (loop^[n] F) := by
    intro n
    induction n with
    | zero => exact fun j k F h => by simpa using h
    | succ n ih =>
      intro j k F h
      rw [Function.iterate_succ_apply]
      refine ih j k F.loop (of_suspension (of_iso ?_ (loopCounitIso F)))
      rw [add_assoc, add_assoc]
      exact_mod_cast h
  have e : ∀ i : ℤ, i - ((-m).toNat : ℤ) + (m.toNat : ℤ) = i + m := fun i => by omega
  have h' := hs m.toNat _ _ _ (hl (-m).toNat (j - ((-m).toNat : ℤ)) (k - ((-m).toNat : ℤ)) F (by
    rwa [sub_add_cancel, sub_add_cancel]))
  rwa [e, e] at h'

end HasCharacterSequence

variable {H I : SequentialSpectrum.{u}} {θ : H.homotopyGroup 0 →* Multiplicative ℂ}
  {ε : I.homotopyGroup 0 →* ℂˣ} {f : H ⟶ I}

open FurtherNotions.RotationSymmetry (pullbackCharacter_comp_map)

/-- The homotopy fibre of the exponential has the sequence, the long exact sequence of the
fibre. -/
theorem hasCharacterSequence_fiber (hH : H.IsEilenbergMacLane θ) (hR : H.RepresentsCharacters θ)
    (hI : I.IsBrownComenetzDual ε) (hf : RepresentsExponential f θ ε) :
    HasCharacterSequence (-1) 0 (fiber f) := by
  refine ⟨θ.comp (Hom.homotopyGroupMap (fiberProj f) 0),
    hH.1.1.comp (injective_homotopyGroupMap_fiberProj f 0
      (subsingleton_homotopyGroup_of_pos_of_character I ε (fun B => (hI B).1.1) 1 one_pos)),
    Set.ext fun a => ⟨?_, fun ha => ?_⟩, fun B χ hχ => ?_, ?_⟩
  · rintro ⟨z, rfl⟩
    refine (hf _).symm.trans ?_
    rw [homotopyGroupMap_fiberProj_comp f 0 z, map_one, Units.val_one]
  · obtain ⟨x, rfl⟩ := hH.1.2 a
    obtain ⟨z, rfl⟩ := exists_homotopyGroupMap_fiberProj_eq f 0 x
      (injective_character_of_sphereUnit I ε (hI sphereSpectrum).1.1
        (Units.ext ((hf x).trans (ha.trans (congrArg Units.val (map_one ε)).symm))))
    exact ⟨z, rfl⟩
  · have h0 (b : B.homotopyGroup 0) : pullbackCharacter ε (0 : HomotopyClasses B I) b = 1 :=
      (congrArg ε (hoHomotopyGroupCommGrp_map_zero (toHomotopyCategory.obj B)
        (toHomotopyCategory.obj I) 0 b)).trans (map_one ε)
    obtain ⟨φ, rfl⟩ := (hR B).2 χ
    obtain ⟨ψ, rfl⟩ := (exists_comp_map_fiberProj_eq_iff f φ).2 ((hI B).1.1
      (MonoidHom.ext fun b => Units.ext ((pullbackCharacter_comp_map hf φ b).trans
        ((hχ b).trans (congrArg Units.val (h0 b)).symm))))
    exact ⟨ψ, MonoidHom.ext fun b => congrArg θ
      (map_comp_hom_apply (F := hoHomotopyGroupCommGrp 0) ψ (toHomotopyCategory.map (fiberProj f))
        b).symm⟩
  obtain ⟨τ, hτ⟩ := exists_mulEquiv_suspension.{u} (-1) 0 (by norm_num)
  -- the characters of `π_{-1} B` are the classes of maps from the suspension of `B` to `I`
  let P (B : SequentialSpectrum.{u}) :
      Multiplicative (HomotopyClasses B.suspension I) ≃* (B.homotopyGroup (-1) →* ℂˣ) :=
    (MulEquiv.ofBijective (MonoidHom.mk' (fun ξ => pullbackCharacter ε ξ.toAdd)
      fun ξ ξ' => (hI B.suspension).2 ξ.toAdd ξ'.toAdd) (hI B.suspension).1).trans
        (τ B).symm.monoidHomCongrLeft
  have hP : ∀ B ξ b, P B ξ b = pullbackCharacter ε ξ.toAdd (τ B b) := fun _ _ _ => rfl
  refine ⟨fun B => (AddMonoidHom.toMultiplicative (connecting f B)).comp (P B).symm.toMonoidHom,
    fun B c => ?_, fun B ψ => ?_, fun B B' b c => ?_⟩
  · obtain ⟨ξ, rfl⟩ := (P B).surjective c
    refine Iff.trans (iff_of_eq (congrArg (fun ζ => connecting f B (Multiplicative.toAdd ζ) = 0)
      ((P B).symm_apply_apply ξ))) ((connecting_eq_zero_iff f B _).trans ⟨?_, ?_⟩)
    · rintro ⟨η, hη⟩
      refine ⟨(θ.comp ((hoHomotopyGroupCommGrp 0).map η).hom).comp (τ B).toMonoidHom,
        MonoidHom.ext fun b => Units.ext ((pullbackCharacter_comp_map hf η (τ B b)).symm.trans ?_)⟩
      rw [hη, hP]
    · rintro ⟨a, ha⟩
      obtain ⟨η, hη⟩ := (hR B.suspension).2 (a.comp (τ B).symm.toMonoidHom)
      refine ⟨η, (hI B.suspension).1.1 (MonoidHom.ext fun z => Units.ext
        ((pullbackCharacter_comp_map hf η z).trans ?_))⟩
      have h := congrArg Units.val (DFunLike.congr_fun ha ((τ B).symm z))
      rw [hP, MulEquiv.apply_symm_apply] at h
      exact (congrArg (fun w => Complex.exp (Multiplicative.toAdd w))
        (DFunLike.congr_fun hη z)).trans h
  · have h : (θ.comp (Hom.homotopyGroupMap (fiberProj f) 0)).comp
        ((hoHomotopyGroupCommGrp 0).map ψ).hom = 1 ↔
          ψ ≫ toHomotopyCategory.map (fiberProj f) = 0 := by
      refine Iff.trans ?_ (hR B).1.eq_iff
      refine Eq.congr (MonoidHom.ext fun b => congrArg θ (map_comp_hom_apply
        (F := hoHomotopyGroupCommGrp 0) ψ (toHomotopyCategory.map (fiberProj f)) b).symm)
        (MonoidHom.ext fun b => ?_)
      exact ((congrArg θ (hoHomotopyGroupCommGrp_map_zero _ _ 0 b)).trans (map_one θ)).symm
    refine h.trans ((exists_connecting_eq_iff f B ψ).symm.trans ⟨?_, ?_⟩)
    · rintro ⟨ξ, rfl⟩
      exact ⟨P B (.ofAdd ξ), congrArg (fun ζ => Multiplicative.ofAdd (connecting f B
        (Multiplicative.toAdd ζ))) ((P B).symm_apply_apply _)⟩
    · rintro ⟨c, hc⟩
      exact ⟨_, Multiplicative.ofAdd.injective hc⟩
  · obtain ⟨ξ, rfl⟩ := (P B).surjective c
    have h : (P B ξ).comp ((hoHomotopyGroupCommGrp (-1)).map b).hom =
        P B' (.ofAdd (hoSuspension.map b ≫ ξ.toAdd)) := MonoidHom.ext fun y =>
      (congrArg (pullbackCharacter ε ξ.toAdd) (hτ b y)).trans (congrArg ε (map_comp_hom_apply
        (F := hoHomotopyGroupCommGrp 0) (hoSuspension.map b) ξ.toAdd (τ B' y)).symm)
    refine (congrArg (fun c => Multiplicative.ofAdd (connecting f B' ((P B').symm c).toAdd))
      h).trans ?_
    refine (congrArg (fun ζ => Multiplicative.ofAdd (connecting f B' (Multiplicative.toAdd ζ)))
      ((P B').symm_apply_apply _)).trans ?_
    refine (congrArg Multiplicative.ofAdd (connecting_map_comp f b ξ.toAdd)).trans ?_
    exact congrArg (fun ζ => Multiplicative.ofAdd (b ≫ connecting f B (Multiplicative.toAdd ζ)))
      ((P B).symm_apply_apply ξ).symm

open FurtherNotions.CharacterDual Abelian

/-- **The universal property (5.17) of the Anderson dual** `K = Σ^m I_{ℤ(1)}`: the group `π_m K` is
`ℤ(1)`, and for every spectrum `B` the homomorphisms on `π_m` are the last map of an exact sequence
`0 → Ext¹ (π_{m-1} B, ℤ(1)) → [B, K] → Hom (π_m B, ℤ(1)) → 0`, natural in `B`. -/
theorem IsAndersonDual.exists_shortExact {m : ℤ} {K : SequentialSpectrum.{0}}
    (hK : IsAndersonDual m K) :
    ∃ (κ : K.homotopyGroup m ≃* Multiplicative Periods)
      (δ : ∀ B : SequentialSpectrum.{0}, Ext (ModuleCat.of ℤ (Additive (B.homotopyGroup (m - 1))))
        (ModuleCat.of ℤ Periods) 1 →+ HomotopyClasses B K),
      (∀ B, Function.Injective (δ B) ∧
        (∀ g, (∃ e, δ B e = g) ↔ κ.toMonoidHom.comp ((hoHomotopyGroupCommGrp m).map g).hom = 1) ∧
        Function.Surjective fun g : HomotopyClasses B K =>
          κ.toMonoidHom.comp ((hoHomotopyGroupCommGrp m).map g).hom) ∧
      ∀ (B B' : SequentialSpectrum.{0}) (b : HomotopyClasses B' B) e,
        δ B' ((Ext.mk₀ (ModuleCat.ofHom (MonoidHom.toAdditive
          ((hoHomotopyGroupCommGrp (m - 1)).map b).hom).toIntLinearMap)).comp e (zero_add 1)) =
            b ≫ δ B e := by
  obtain ⟨H, I, θ, ε, f, hH, hR, hI, hf, ⟨i⟩⟩ := hK
  have h := ((hasCharacterSequence_fiber hH hR hI hf).shift m).of_iso i
  rw [neg_add_eq_sub, zero_add] at h
  obtain ⟨κ, hκ, hS, h, Φ, hΦ, hΦ', hn⟩ := h
  have hmem (y) : (κ y).toAdd ∈ Periods := mem_periods_iff.2
    (show κ y ∈ {a | Complex.exp (Multiplicative.toAdd a) = 1} from hS ▸ Set.mem_range_self y)
  let κ' : K.homotopyGroup m →* Multiplicative Periods :=
    MonoidHom.mk' (fun y => Multiplicative.ofAdd ⟨(κ y).toAdd, hmem y⟩) fun x y =>
      Subtype.ext (map_mul κ x y)
  have hκ' : Function.Bijective κ' := ⟨fun x y h => hκ (congrArg Subtype.val h), fun p => by
    obtain ⟨x, hx⟩ : Multiplicative.ofAdd (p.toAdd : ℂ) ∈ Set.range κ :=
      hS ▸ mem_periods_iff.1 p.toAdd.2
    exact ⟨x, Subtype.ext hx⟩⟩
  choose δ hδ hδ' using fun B => exists_comp_characterExtension (Φ B) fun c => (hΦ B c).trans
    (exists_congr fun a => ⟨fun h x => congrArg Units.val (DFunLike.congr_fun h x).symm,
      fun h => MonoidHom.ext fun x => Units.ext (h x).symm⟩)
  refine ⟨MulEquiv.ofBijective κ' hκ', δ, fun B => ⟨hδ B, fun g => ?_, fun χ => ?_⟩,
    fun B B' b e => ?_⟩
  · refine Iff.trans ⟨?_, fun ⟨c, hc⟩ => ⟨_, (hδ' B c).trans (congrArg Multiplicative.toAdd hc)⟩⟩
      ((hΦ' B g).symm.trans ⟨fun h => MonoidHom.ext fun y => Subtype.ext (DFunLike.congr_fun h y),
        fun h => MonoidHom.ext fun y => congrArg Subtype.val (DFunLike.congr_fun h y)⟩)
    rintro ⟨e, rfl⟩
    obtain ⟨c, rfl⟩ := surjective_characterExtension _ e
    exact ⟨c.toMul, congrArg Multiplicative.ofAdd (hδ' B c.toMul).symm⟩
  · obtain ⟨g, hg⟩ := h B ((AddMonoidHom.toMultiplicative Periods.subtype).comp χ)
      fun b => mem_periods_iff.1 (χ b).toAdd.2
    exact ⟨g, MonoidHom.ext fun b => Subtype.ext (DFunLike.congr_fun hg b)⟩
  · obtain ⟨c, rfl⟩ : ∃ c : B.homotopyGroup (m - 1) →* ℂˣ,
        characterExtension _ (Additive.ofMul c) = e := surjective_characterExtension _ e
    rw [hδ' B c]
    have h := mk₀_comp_characterExtension (A := B.homotopyGroup (m - 1))
      (A' := B'.homotopyGroup (m - 1)) ((hoHomotopyGroupCommGrp (m - 1)).map b).hom c
    refine ((congrArg (δ B') h).trans (hδ' B' _)).trans ?_
    rw [hn B B' b c, toAdd_ofAdd]

end SequentialSpectrum
