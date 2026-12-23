/-
The relation of a torus with one hole for the twist and the loop.
-/
import Canon.Lemmas.TensorCat.FactorizableUnimodular
import Canon.Lyubashenko.Proofs.MappingClass.SegmentLanterns
import Canon.Lyubashenko.Proofs.MappingClass.STwist

/-!
# A torus with one hole

The sixth power of the twist and the loop of `F` is a multiple of its ribbon twist. Group
theory applied to the lantern of a prefix shows that their quotient commutes with every prefix
twist; so it is determined by its counit, which is a scalar, and the pairing is non-degenerate.

## Main results

* `Lyubashenko.MappingClass.torus_relation`: the relation.
-/

universe w v u

namespace Lyubashenko.MappingClass

open CategoryTheory MonoidalCategory BraidedCategory TensorCat

/-- The group theory of the torus relation. -/
theorem commute_torus {G : Type*} [Group G] {d b e p z zL X : G} (hdb : Braids d b)
    (heb : Braids e b) (hXb : Braids X b) (hed : Commute e d) (hep : Commute e p)
    (hez : Commute e z) (hdp : Commute d p) (hdz : Commute d z) (hdzL : Commute d zL)
    (hpzL : Commute p zL) (hzzL : Commute z zL) (hbp : Commute b p) (hbz : Commute b z)
    (hbzL : Commute b zL) (hX : X = e⁻¹ * zL⁻¹ * (d * d) * (p * z)) :
    Commute (zL⁻¹ * (d * b) ^ 6) e := by
  set h := b * (d * d) * b with hh
  set W := zL⁻¹ * ((d * d) * (p * z)) with hW
  have hPe : Commute ((d * d) * (p * z)) e :=
    ((hed.symm.mul_left hed.symm).mul_left (hep.symm.mul_left hez.symm))
  have hPL : Commute ((d * d) * (p * z)) zL :=
    ((hdzL.mul_left hdzL).mul_left (hpzL.mul_left hzzL))
  have hhd : Commute h (d * d) := (commute_thereBack hdb).mul_right (commute_thereBack hdb)
  have hhc : ∀ y, Commute b y → Commute d y → Commute h y := fun y hby hdy =>
    (hby.mul_left (hdy.mul_left hdy)).mul_left hby
  have hhW : Commute h W :=
    (hhc zL hbzL hdzL).inv_right.mul_right
      (hhd.mul_right ((hhc p hbp hdp).mul_right (hhc z hbz hdz)))
  have hX' : X = e⁻¹ * W := by rw [hX, hW]; group
  have h1 : h * e = X * h := by
    refine move heb hXb (hed.symm.mul_left hed.symm) ?_
    have hc : X⁻¹ * e⁻¹ * (d * d) = (p * z)⁻¹ * zL := by
      rw [hX', mul_inv_rev, inv_inv, mul_inv_cancel_right, hW, mul_inv_rev, inv_inv, mul_inv_rev,
        mul_assoc, ← (hdzL.mul_left hdzL).eq]
      group
    rw [hc]
    exact ((hbp.mul_right hbz).symm.inv_left).mul_left hbzL.symm
  have h2 : h * (h * e) = (zL * e * zL⁻¹) * (h * h) := by
    have h3 : h * X = X⁻¹ * W * h :=
      calc h * X = h * e⁻¹ * W := by rw [hX']; group
        _ = X⁻¹ * (X * h) * e⁻¹ * W := by group
        _ = X⁻¹ * (h * W) := by rw [← h1]; group
        _ = _ := by rw [hhW.eq]; group
    have h4 : X⁻¹ * W = zL * e * zL⁻¹ :=
      calc X⁻¹ * W = (d * d * (p * z))⁻¹ * (zL * (e * zL⁻¹) * (d * d * (p * z))) := by
            rw [hX', hW]; group
        _ = (d * d * (p * z))⁻¹ * ((d * d * (p * z)) * (zL * (e * zL⁻¹))) := by
            rw [(hPL.mul_right (hPe.mul_right hPL.inv_right)).symm.eq]
        _ = _ := by group
    rw [h1, ← mul_assoc, h3, h4, mul_assoc]
  have hpow : (d * b) ^ 6 = h * h * (d * d * (d * d)) := by
    rw [show (6 : ℕ) = 3 + 3 from rfl, pow_add, pair_pow_three hdb, ← hh]
    calc h * (d * d) * (h * (d * d)) = h * ((d * d) * h) * (d * d) := by group
      _ = _ := by rw [← hhd.eq]; group
  rw [hpow, ← mul_assoc]
  refine Commute.mul_left ?_ ((hed.symm.mul_left hed.symm).mul_left (hed.symm.mul_left hed.symm))
  show zL⁻¹ * (h * h) * e = e * (zL⁻¹ * (h * h))
  rw [mul_assoc, mul_assoc h, h2]
  group

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] [RigidCategory C]
  {θ : 𝟭 C ≅ 𝟭 C} {F : C} {i : ∀ L : C, L ⊗ (ᘁL : C) ⟶ F} {ω : F ⊗ F ⟶ 𝟙_ C}
  {m : F ⊗ F ⟶ F} {N M : F ≅ F} {e : F ⟶ 𝟙_ C} {Λ : 𝟙_ C ⟶ F}
  (H : HasStrandTwists θ i) (hθ : IsRibbon θ)
  (hω : ∀ X Y : C, (i X ⊗ₘ i Y) ≫ ω = coendPairingTangle X Y) (hm : IsLegMul i m)
  (hN : ∀ L : C, i L ≫ N.hom = θ.hom.app L ▷ (ᘁL : C) ≫ i L)
  (hN' : ∀ L : C, i L ≫ N.inv = θ.inv.app L ▷ (ᘁL : C) ≫ i L)
  (he : ∀ X : C, i X ≫ e = ε_ (ᘁX : C) X) (hΛ : IsTwoSidedIntegral m e Λ)
  (hd : Λ ≫ N.inv ≫ e = 𝟙 (𝟙_ C)) (hM : M.hom = insert m (Λ ≫ N.inv))

include hθ hN in
/-- The twist of `F` fixes its unit. -/
theorem coendUnit_comp_twist : coendUnit (𝟭 C) i ≫ N.hom = coendUnit (𝟭 C) i := by
  let : HasLeftDual (𝟙_ C) := LeftRigidCategory.leftDual (𝟙_ C)
  let c : 𝟙_ C ⟶ 𝟙_ C ⊗ (ᘁ(𝟙_ C) : C) :=
    η_ (ᘁ(𝟙_ C) : C) (𝟙_ C) ≫ (ρ_ _).hom ≫ (λ_ _).inv
  have hu : coendUnit (𝟭 C) i = c ≫ i (𝟙_ C) := by simp [coendUnit, c]
  obtain ⟨t, ht⟩ : ∃ t : 𝟙_ C ⟶ 𝟙_ C, t = θ.hom.app (𝟙_ C) := ⟨_, rfl⟩
  have h1 : t = 𝟙 _ := ht.trans hθ.1.app_tensorUnit
  have h2 : i (𝟙_ C) ≫ N.hom = t ▷ (ᘁ(𝟙_ C) : C) ≫ i (𝟙_ C) := by subst ht; exact hN _
  rw [hu, Category.assoc, h2, h1, id_whiskerRight, Category.id_comp]

variable (k : Type w) [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] {Δ : F ⟶ F ⊗ F} {γ : F ⟶ F} {c : k}
  (hΔ : ∀ X : C, i X ≫ Δ = coendComulLeg X ≫ (i X ⊗ₘ i X))
  (hγ : ∀ X : C, i X ≫ γ = dualCoendAntipodeTangle X ≫ i (ᘁX : C)) (hnd : IsNondegeneratePairing ω)
  (hdp : Λ ≫ N.hom ≫ e = c • 𝟙 (𝟙_ C))

include k H hθ hω hm hN hN' he hΛ hd hM hΔ hγ hnd hdp in
/-- The counit after the square of `N μ N`. -/
theorem twist_loop_sq_comp_counit :
    (N.hom ≫ M.hom ≫ N.hom) ≫ (N.hom ≫ M.hom ≫ N.hom) ≫ e = c • e := by
  obtain ⟨G, hG⟩ : ∃ G : F ⟶ F, G = N.hom ≫ M.hom ≫ N.hom := ⟨_, rfl⟩
  rw [← hG]
  have hA : M.hom ▷ F ≫ ω = F ◁ N.hom ≫ ω := by
    rw [hM]; exact insert_whiskerRight_pairing H.toIsLegFamily hθ hω hm hN hN' he hΛ hd hΔ
  have hA' : F ◁ M.hom ≫ ω = N.hom ▷ F ≫ ω := by
    rw [hM]; exact whiskerLeft_insert_pairing hθ hω hm hN hN' he hΛ hd H
  obtain ⟨u, hu⟩ : ∃ u : 𝟙_ C ⟶ F, u = coendUnit (𝟭 C) i := ⟨_, rfl⟩
  have hue : (ρ_ F).inv ≫ F ◁ u ≫ ω = e := hu ▸ H.pairing_unit hω he
  have huN : u ≫ N.hom = u := hu ▸ coendUnit_comp_twist hθ hN
  have huM : u ≫ M.hom = Λ ≫ N.inv := by
    refine hnd.hom_ext_right ?_
    rw [← cancel_epi (ρ_ F).inv, MonoidalCategory.whiskerLeft_comp, Category.assoc, hA',
      whisker_exchange_assoc, ← rightUnitor_inv_naturality_assoc, hue,
      H.loop_inv_twist hθ hω hm he hN' hΛ.2, hd, Category.comp_id]
  have huM' : Λ ≫ N.hom ≫ M.hom = c • u := by
    refine hnd.hom_ext_right ?_
    rw [← cancel_epi (ρ_ F).inv, ← Category.assoc Λ, MonoidalCategory.whiskerLeft_comp,
      Category.assoc, hA', whisker_exchange_assoc, ← rightUnitor_inv_naturality_assoc,
      H.loop_twist hθ hω hm he hγ hN hΛ.2, hdp]
    simp only [MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul, hue]
    simp
  have hsym : G ▷ F ≫ ω = F ◁ G ≫ ω := by
    have hb : N.hom ≫ M.hom ≫ N.hom = M.hom ≫ N.hom ≫ M.hom := by
      rw [hM]; exact twist_braid_insert H hθ hN hN' hm he hΛ hd
    rw [hG]
    calc _ = N.hom ▷ F ≫ M.hom ▷ F ≫ F ◁ M.hom ≫ ω := by
          rw [hA']; simp only [comp_whiskerRight, Category.assoc]
      _ = F ◁ M.hom ≫ N.hom ▷ F ≫ F ◁ N.hom ≫ ω := by
          rw [← whisker_exchange_assoc, ← whisker_exchange_assoc, hA]
      _ = _ := by
          rw [← whisker_exchange_assoc, ← hA', hb]
          simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  have hug : u ≫ G ≫ G = c • u := by
    rw [hG, ← Category.assoc, reassoc_of% huN, reassoc_of% huM, Iso.inv_hom_id, Category.comp_id,
      reassoc_of% huM', Linear.smul_comp, huN]
  rw [← hue, rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc, hsym,
    rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc, ← whisker_exchange_assoc, hsym,
    ← MonoidalCategory.whiskerLeft_comp_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
    Category.assoc, hug]
  simp

include k H hθ hω hm hN hN' he hΛ hd hM hΔ hγ hnd hdp in
/-- **The torus with one hole.** -/
theorem torus_relation :
    ((unitOfIso N * unitOfIso M) ^ 6).1.asHom = (c * c) • θ.hom.app F := by
  obtain ⟨x, hx⟩ : ∃ x : (End F)ˣ, x = (twistUnit θ F)⁻¹ * (unitOfIso N * unitOfIso M) ^ 6 :=
    ⟨_, rfl⟩
  have hb : N.hom ≫ M.hom ≫ N.hom = M.hom ≫ N.hom ≫ M.hom := by
    rw [hM]; exact twist_braid_insert H hθ hN hN' hm he hΛ hd
  have h6 : ((unitOfIso N * unitOfIso M) ^ 6).1.asHom =
      ((N.hom ≫ M.hom ≫ N.hom) ≫ (N.hom ≫ M.hom ≫ N.hom)) ≫
        (N.hom ≫ M.hom ≫ N.hom) ≫ (N.hom ≫ M.hom ≫ N.hom) := by
    have h3 : M.hom ≫ N.hom ≫ M.hom ≫ N.hom ≫ M.hom ≫ N.hom =
        (N.hom ≫ M.hom ≫ N.hom) ≫ (N.hom ≫ M.hom ≫ N.hom) := by
      conv_rhs => arg 1; rw [hb]
      simp only [Category.assoc]
    simp only [show (6 : ℕ) = 1 + 1 + 1 + 1 + 1 + 1 from rfl, pow_add, pow_one, mul_asHom,
      End.asHom, unitOfIso, Category.assoc]
    simp only [Category.assoc] at h3
    rw [← h3, reassoc_of% h3]
  have htwe : θ.hom.app F ≫ e = e := by
    have h : e ≫ θ.hom.app (𝟙_ C) = θ.hom.app F ≫ e := θ.hom.naturality e
    rw [← h, hθ.1.app_tensorUnit]; exact Category.comp_id e
  have hxe : x.1.asHom ≫ e = (c * c) • e := by
    have hg := twist_loop_sq_comp_counit H hθ hω hm hN hN' he hΛ hd hM k hΔ hγ hnd hdp
    have h : θ.hom.app F ≫ x.1.asHom = ((unitOfIso N * unitOfIso M) ^ 6).1.asHom := by
      have : x * twistUnit θ F = (unitOfIso N * unitOfIso M) ^ 6 := by
        rw [hx, mul_assoc, (commute_twistUnit θ _).eq, inv_mul_cancel_left]
      exact congrArg (fun z : (End F)ˣ => z.1.asHom) this
    have h' : x.1.asHom ≫ θ.hom.app F = θ.hom.app F ≫ x.1.asHom := θ.hom.naturality x.1.asHom
    calc x.1.asHom ≫ e = x.1.asHom ≫ θ.hom.app F ≫ e := by rw [htwe]
      _ = ((unitOfIso N * unitOfIso M) ^ 6).1.asHom ≫ e := by rw [← h, ← h', Category.assoc]
      _ = _ := by
        rw [h6]; simp only [Category.assoc] at hg ⊢
        rw [hg, Linear.comp_smul, Linear.comp_smul, Linear.comp_smul, Linear.comp_smul,
          Linear.comp_smul, Linear.comp_smul, hg, smul_smul]
  have hcomm : ∀ U : C, Commute (onRight U F x) (prefixTwist H U) := fun U => by
    rw [hx, map_mul, map_inv, map_pow, map_mul]
    refine commute_torus (p := onLeft U F (twistUnit θ U)) (z := twistUnit θ (U ⊗ F)) ?_
      (prefixTwist_braids H hθ hN hN' hm he hΛ hd hM U)
      (flipPrefixTwist_braids H hθ hN hN' hm he hΛ hd hM U) ?_ ?_ (commute_twistUnit θ _) ?_
      (commute_twistUnit θ _) ?_ ?_ (commute_twistUnit θ _).symm ?_ (commute_twistUnit θ _) ?_
      rfl
    · refine (braids_of_asHom (x := unitOfIso N) (y := unitOfIso M) ?_).map (onRight U F)
      exact hb
    · exact ((actsBy_meridian hN U).commute_prefixTwist H).symm
    · exact (commute_onLeft_prefixTwist H U _).symm
    · exact (commute_onLeft_onRight _ _).symm
    · exact (commute_twistUnit θ (unitOfIso N)).map (onRight U F)
    · exact commute_onLeft_onRight _ _
    · exact (commute_onLeft_onRight _ _).symm
    · exact (commute_twistUnit θ (unitOfIso M)).map (onRight U F)
  obtain ⟨a, ha⟩ : ∃ a : F ⟶ F, a = x.1.asHom := ⟨_, rfl⟩
  have haN : a ≫ N.hom = N.hom ≫ a := by
    have h : Commute x (unitOfIso N) := by
      have h0 : Braids (unitOfIso N) (unitOfIso M) := braids_of_asHom hb
      have h1 : Commute (unitOfIso N) ((unitOfIso N * unitOfIso M) ^ 6) := by
        have h2 := commute_thereBack h0
        rw [show (6 : ℕ) = 3 + 3 from rfl, pow_add, pair_pow_three h0]
        exact ((h2.symm.mul_right ((Commute.refl _).mul_right (Commute.refl _))).mul_right
          (h2.symm.mul_right ((Commute.refl _).mul_right (Commute.refl _))))
      rw [hx]
      exact ((commute_twistUnit θ (unitOfIso N)).inv_right.mul_right h1).symm
    exact (congrArg (fun z : (End F)ˣ => z.1.asHom) h.eq).symm |> fun H => by rw [ha]; exact H
  have hL : ∀ U : C, ∃ L : U ⊗ F ⟶ U ⊗ F, (∀ A : C, U ◁ i A ≫ L =
      𝟙 _ ⊗≫ ((β_ U A).hom ≫ (β_ A U).hom) ▷ (ᘁA : C) ⊗≫ U ◁ i A) ∧ U ◁ a ≫ L = L ≫ U ◁ a :=
    fun U => by
    obtain ⟨L, hL, hsplit, -, -⟩ := exists_monodromy H hθ hN hN' U
    obtain ⟨t, ht⟩ : ∃ t : U ≅ U, t = isoOfUnit (twistUnit θ U) := ⟨_, rfl⟩
    have h := congrArg (fun z : (End (U ⊗ F))ˣ => z.1.asHom) (hcomm U).eq
    simp only [mul_asHom, onRight_val, ← ha, hsplit, Category.assoc] at h
    rw [show (twistUnit θ U).1.asHom = t.hom by rw [ht]; rfl, ← MonoidalCategory.whiskerLeft_comp,
      ← haN, MonoidalCategory.whiskerLeft_comp, ← whisker_exchange_assoc] at h
    refine ⟨L.hom, hL, ?_⟩
    rw [← cancel_mono (t.hom ▷ F ≫ U ◁ N.hom)]
    simpa only [Category.assoc] using h.symm
  have hfin : a = (c * c) • 𝟙 F := by
    refine hnd.hom_ext_right (H.right_hom_ext fun X => ?_)
    obtain ⟨L, hM', hLa⟩ := hL (ᘁX : C)
    have key : i X ▷ F ≫ ω =
        𝟙 _ ⊗≫ X ◁ (L ≫ (ᘁX : C) ◁ e ≫ (ρ_ (ᘁX : C)).hom) ≫ ε_ (ᘁX : C) X := by
      refine H.left_hom_ext fun A => ?_
      calc (X ⊗ (ᘁX : C)) ◁ i A ≫ i X ▷ F ≫ ω = coendPairingTangle X A := by
            rw [← hω, MonoidalCategory.tensorHom_def', Category.assoc]
        _ = 𝟙 _ ⊗≫ X ◁ (𝟙 ((ᘁX : C) ⊗ (A ⊗ (ᘁA : C))) ⊗≫
              ((β_ (ᘁX : C) A).hom ≫ (β_ A (ᘁX : C)).hom) ▷ (ᘁA : C) ⊗≫
              (ᘁX : C) ◁ (i A ≫ e) ≫ (ρ_ _).hom) ≫ ε_ (ᘁX : C) X := by
            rw [he]
            simp only [coendPairingTangle, monoidalComp, MonoidalCategory.tensorHom_def']
            monoidal
        _ = 𝟙 _ ⊗≫ X ◁ ((ᘁX : C) ◁ i A ≫ L ≫ (ᘁX : C) ◁ e ≫ (ρ_ _).hom) ≫ ε_ (ᘁX : C) X := by
            rw [reassoc_of% hM' A]
            simp only [monoidalComp, MonoidalCategory.whiskerLeft_comp, Category.assoc]
        _ = _ := by simp only [monoidalComp]; monoidal
    have he2 : a ≫ e = (c * c) • e := by rw [ha]; exact hxe
    calc i X ▷ F ≫ F ◁ a ≫ ω
        = 𝟙 _ ⊗≫ X ◁ (((ᘁX : C) ◁ a ≫ L) ≫ (ᘁX : C) ◁ e ≫ (ρ_ _).hom) ≫ ε_ (ᘁX : C) X := by
          rw [← whisker_exchange_assoc, key]
          simp only [monoidalComp]; monoidal
      _ = 𝟙 _ ⊗≫ X ◁ (L ≫ (ᘁX : C) ◁ (a ≫ e) ≫ (ρ_ _).hom) ≫ ε_ (ᘁX : C) X := by
          rw [hLa]
          simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp]
      _ = (c * c) • (i X ▷ F ≫ ω) := by
          rw [he2, key]
          simp [monoidalComp]
      _ = _ := by simp
  have h : x * twistUnit θ F = (unitOfIso N * unitOfIso M) ^ 6 := by
    rw [hx, mul_assoc, (commute_twistUnit θ _).eq, inv_mul_cancel_left]
  rw [← h, mul_asHom, ← ha, hfin]
  exact Linear.comp_smul _ _ _ _ _ _ |>.trans (by rw [Category.comp_id]; rfl)

end Lyubashenko.MappingClass
