import Canon.NumberTheory.PAdicHodge.PotentiallyAdmissible
import Canon.NumberTheory.PAdicHodge.Admissible
import Mathlib.FieldTheory.KrullTopology

open TensorProduct Representation

noncomputable section

namespace PotentiallyAdmissibleSanity

/-- The family `{G}` of subgroups of `G`. -/
def topFamily (G : Type*) [Group G] : Subgroup.InfClosedFamily G :=
  ⟨{⊤}, Set.singleton_nonempty _, fun a ha b hb => by
    rw [Set.mem_singleton_iff] at ha hb ⊢
    rw [ha, hb, inf_idem]⟩

/-- The trivial action of `Multiplicative ℤ` on `ℚ`. -/
instance trivAction : MulSemiringAction (Multiplicative ℤ) ℚ where
  smul _ x := x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero _ := rfl
  smul_add _ _ _ := rfl
  smul_one _ := rfl
  smul_mul _ _ _ := rfl

instance : SMulCommClass (Multiplicative ℤ) ℚ ℚ := ⟨fun _ _ _ => rfl⟩

/-- The character `n ↦ 2^n` of `Multiplicative ℤ` on `ℚ`. -/
def twoRep : Representation ℚ (Multiplicative ℤ) ℚ :=
  (algebraMap ℚ (Module.End ℚ ℚ)).toMonoidHom.comp
    ((Units.coeHom ℚ).comp (zpowersHom ℚˣ (Units.mk0 2 two_ne_zero)))

theorem twoRep_gen_apply (v : ℚ) : twoRep (Multiplicative.ofAdd 1) v = 2 * v := by
  change algebraMap ℚ (Module.End ℚ ℚ) (((Units.mk0 (2 : ℚ) two_ne_zero) ^
    Multiplicative.toAdd (Multiplicative.ofAdd (1 : ℤ)) : ℚˣ) : ℚ) v = 2 * v
  rw [toAdd_ofAdd, zpow_one, Module.algebraMap_end_apply, Units.val_mk0, smul_eq_mul]

section Generic

variable {E G B : Type*} [Field E] [Group G] [CommRing B] [Algebra E B] [MulSemiringAction G B]
  [SMulCommClass G E B] {V : Type*} [AddCommGroup V] [Module E V]

/-- If the trivial subgroup belongs to `𝓗`, then `F = lim.ind B^H` is all of `B`. -/
theorem fixedSubalgebra_eq_top_of_bot_mem (𝓗 : Subgroup.InfClosedFamily G) (hbot : ⊥ ∈ 𝓗.sets) :
    𝓗.fixedSubalgebra E B = ⊤ :=
  eq_top_iff.2 fun b _ => show ∃ H ∈ 𝓗.sets, ∀ h ∈ H, h • b = b from
    ⟨⊥, hbot, fun h hh => by rw [Subgroup.mem_bot.1 hh, one_smul]⟩

/-- For `𝓗 = {G}`, `F` is `B^G`. -/
theorem fixedSubalgebra_topFamily :
    (topFamily G).fixedSubalgebra E B = FixedPoints.subalgebra E B G := by
  ext b
  change (∃ H ∈ ({⊤} : Set (Subgroup G)), ∀ h ∈ H, h • b = b) ↔ ∀ g : G, g • b = b
  constructor
  · rintro ⟨H, hH, hb⟩ g
    rw [Set.mem_singleton_iff] at hH
    exact hb g (by rw [hH]; exact Subgroup.mem_top g)
  · exact fun hb => ⟨⊤, Set.mem_singleton _, fun g _ => hb g⟩

/-- For `𝓗 = {G}`, `D_B^𝓗(V)` is `D_B(V) = (B ⊗_E V)^G`. -/
theorem relPeriodModule_topFamily (ρ : Representation E G V) :
    (relPeriodModule B (topFamily G) ρ : Set (B ⊗[E] V)) = periodModule B ρ := by
  ext x
  change (∃ H ∈ ({⊤} : Set (Subgroup G)),
      ∀ h ∈ H, (ofDistribMulAction E G B).tprod ρ h x = x) ↔
    x ∈ invariants ((ofDistribMulAction E G B).tprod ρ)
  rw [mem_invariants]
  constructor
  · rintro ⟨H, hH, hx⟩ g
    rw [Set.mem_singleton_iff] at hH
    exact hx g (by rw [hH]; exact Subgroup.mem_top g)
  · exact fun hx => ⟨⊤, Set.mem_singleton _, fun g _ => hx g⟩

/-- `D_B^𝓗` sends the identity to the identity. -/
theorem relPeriodModule.map_id (𝓗 : Subgroup.InfClosedFamily G) (ρ : Representation E G V) :
    relPeriodModule.map B 𝓗 (IntertwiningMap.id ρ) = LinearMap.id := by
  refine LinearMap.ext fun x => Subtype.ext ?_
  change LinearMap.baseChange B (IntertwiningMap.id ρ).toLinearMap (x : B ⊗[E] V) = x
  rw [IntertwiningMap.toLinearMap_id, LinearMap.baseChange_id, LinearMap.id_apply]

/-- If the trivial subgroup belongs to `𝓗`, every representation is `(B,𝓗)`-admissible. -/
theorem isPotentiallyPeriodAdmissible_of_bot_mem (𝓗 : Subgroup.InfClosedFamily G)
    (hbot : ⊥ ∈ 𝓗.sets) (ρ : Representation E G V) : IsPotentiallyPeriodAdmissible B 𝓗 ρ := by
  have hF (b : B) : b ∈ 𝓗.fixedSubalgebra E B := show ∃ H ∈ 𝓗.sets, ∀ h ∈ H, h • b = b from
    ⟨⊥, hbot, fun h hh => by rw [Subgroup.mem_bot.1 hh, one_smul]⟩
  have hD (x : B ⊗[E] V) : x ∈ relPeriodModule B 𝓗 ρ :=
    show ∃ H ∈ 𝓗.sets, ∀ h ∈ H, (ofDistribMulAction E G B).tprod ρ h x = x from
      ⟨⊥, hbot, fun h hh => by rw [Subgroup.mem_bot.1 hh, map_one, Module.End.one_apply]⟩
  set α := relPeriodComparison B 𝓗 ρ
  have hα (z : B ⊗[𝓗.fixedSubalgebra E B] relPeriodModule B 𝓗 ρ) :
      (1 : B) ⊗ₜ[𝓗.fixedSubalgebra E B] (⟨α z, hD _⟩ : relPeriodModule B 𝓗 ρ) = z := by
    induction z using TensorProduct.induction_on with
    | zero =>
      rw [show (⟨α 0, hD _⟩ : relPeriodModule B 𝓗 ρ) = 0 from Subtype.ext (map_zero α), tmul_zero]
    | tmul b d =>
      have : (⟨α (b ⊗ₜ d), hD _⟩ : relPeriodModule B 𝓗 ρ) =
          (⟨b, hF b⟩ : 𝓗.fixedSubalgebra E B) • d := Subtype.ext rfl
      rw [this, ← smul_tmul, Subalgebra.smul_def, smul_eq_mul, mul_one]
    | add z z' hz hz' =>
      rw [show (⟨α (z + z'), hD _⟩ : relPeriodModule B 𝓗 ρ) = ⟨α z, hD _⟩ + ⟨α z', hD _⟩ from
        Subtype.ext (map_add α z z'), tmul_add, hz, hz']
  refine ⟨fun z z' h => ?_, fun x => ⟨1 ⊗ₜ ⟨x, hD x⟩, one_smul B x⟩⟩
  have := congrArg (fun y => (1 : B) ⊗ₜ[𝓗.fixedSubalgebra E B]
    (⟨y, hD y⟩ : relPeriodModule B 𝓗 ρ)) h
  exact (hα z).symm.trans (this.trans (hα z'))

/-- `(B_𝓗)^G = F`: the `G`-invariant elements of `B_𝓗` are the constants with value in `F`. -/
theorem smul_eq_self_iff_inducedSubalgebra (𝓗 : Subgroup.InfClosedFamily G)
    (f : 𝓗.inducedSubalgebra E B) :
    (∀ g : G, g • f = f) ↔ ∃ b ∈ 𝓗.fixedSubalgebra E B, ∀ x, (f : G → B) x = b := by
  have hev (g x : G) : ((g • f : 𝓗.inducedSubalgebra E B) : G → B) x = (f : G → B) (x * g) := rfl
  constructor
  · intro hf
    have hc (x : G) : (f : G → B) x = (f : G → B) 1 := by
      have := congrFun (congrArg Subtype.val (hf x)) 1
      rwa [hev, one_mul] at this
    obtain ⟨H, hH, hfe⟩ := f.2
    refine ⟨(f : G → B) 1, show ∃ H ∈ 𝓗.sets, ∀ h ∈ H, h • (f : G → B) 1 = (f : G → B) 1 from
      ⟨H, hH, fun h hh => ?_⟩, hc⟩
    rw [← hfe h hh 1, mul_one, hc h]
  · rintro ⟨b, -, hb⟩ g
    exact Subtype.ext (funext fun x => by rw [hev, hb, hb])

/-- For `𝓗 = {G}`, `B_𝓗` is the ring of `G`-equivariant `f`, determined by `f(1)`:
`f(x) = x f(1)`. -/
theorem mem_inducedSubalgebra_topFamily_iff (f : G → B) :
    f ∈ (topFamily G).inducedSubalgebra E B ↔ ∀ x, f x = x • f 1 := by
  constructor
  · rintro ⟨H, hH, hf⟩ x
    have hH' : H = ⊤ := hH
    rw [← hf x (by rw [hH']; exact Subgroup.mem_top x) 1, mul_one]
  · intro hf
    exact show ∃ H ∈ (topFamily G).sets, ∀ h ∈ H, ∀ x, f (h * x) = h • f x from
      ⟨⊤, Set.mem_singleton _, fun h _ x => by rw [hf (h * x), hf x, mul_smul]⟩

end Generic

/-- `twoRep` is not `(ℚ, {G})`-admissible for the trivial action on `ℚ`: `D = 0`. -/
theorem not_isPotentiallyPeriodAdmissible_twoRep :
    ¬ IsPotentiallyPeriodAdmissible ℚ (topFamily (Multiplicative ℤ)) twoRep := by
  have hlid (y : ℚ ⊗[ℚ] ℚ) : TensorProduct.lid ℚ ℚ ((ofDistribMulAction ℚ (Multiplicative ℤ)
      ℚ).tprod twoRep (Multiplicative.ofAdd 1) y) = 2 * TensorProduct.lid ℚ ℚ y := by
    induction y using TensorProduct.induction_on with
    | zero => simp only [map_zero, mul_zero]
    | tmul a v =>
      rw [Representation.tprod_apply, map_tmul, lid_tmul, lid_tmul, twoRep_gen_apply]
      change a * (2 * v) = 2 * (a * v)
      ring
    | add y z hy hz => rw [map_add, map_add, hy, hz, map_add, mul_add]
  have hD (d : relPeriodModule ℚ (topFamily (Multiplicative ℤ)) twoRep) :
      (d : ℚ ⊗[ℚ] ℚ) = 0 := by
    obtain ⟨H, hH, hd⟩ := d.2
    have hH' : H = ⊤ := hH
    have h2 := congrArg (TensorProduct.lid ℚ ℚ)
      (hd (Multiplicative.ofAdd 1) (by rw [hH']; exact Subgroup.mem_top _))
    rw [hlid] at h2
    have h0 : TensorProduct.lid ℚ ℚ (d : ℚ ⊗[ℚ] ℚ) = 0 := by linarith
    exact (TensorProduct.lid ℚ ℚ).map_eq_zero_iff.1 h0
  have hα (z) : relPeriodComparison ℚ (topFamily (Multiplicative ℤ)) twoRep z = 0 := by
    induction z using TensorProduct.induction_on with
    | zero => exact map_zero _
    | tmul b d => exact (congrArg (b • ·) (hD d)).trans (smul_zero b)
    | add y y' hy hy' => rw [map_add, hy, hy', add_zero]
  rintro ⟨-, hsurj⟩
  obtain ⟨z, hz⟩ := hsurj ((1 : ℚ) ⊗ₜ (1 : ℚ))
  have h1 := congrArg (TensorProduct.lid ℚ ℚ) (hz.symm.trans (hα z))
  rw [lid_tmul, one_smul, map_zero] at h1
  exact one_ne_zero h1

/-- The open subgroups of a topological group form a `⊓`-closed family (`G` itself is open). -/
def openSubgroupFamily (G : Type*) [Group G] [TopologicalSpace G] :
    Subgroup.InfClosedFamily G where
  sets := {H | IsOpen (H : Set G)}
  nonempty := ⟨⊤, isOpen_univ⟩
  infClosed _ hH₁ _ hH₂ := IsOpen.inter hH₁ hH₂

/-- Fontaine's family `𝓗` of open subgroups of `G_{ℚ_2} = Gal(ℚ̄_2/ℚ_2)` (Krull topology), the
family indexing potential admissibility. See more: Fontaine, Représentations p-adiques semi-stables,
§1.8.1–1.8.3; the model `G = G_K`, `𝓗` = the open subgroups is §1.8.5. -/
def galoisOpenFam : Subgroup.InfClosedFamily Gal(PadicAlgCl 2/ℚ_[2]) :=
  openSubgroupFamily _

/-- A subgroup of `G_{ℚ_2}` lies in `galoisOpenFam` iff it is open for the Krull topology. -/
theorem mem_galoisOpenFam_iff (H : Subgroup Gal(PadicAlgCl 2/ℚ_[2])) :
    H ∈ galoisOpenFam.sets ↔ IsOpen (H : Set Gal(PadicAlgCl 2/ℚ_[2])) :=
  Iff.rfl

/-- The action of `G_{ℚ_p}` on `ℂ_[p]` extends its action on `ℚ̄_p`. -/
theorem toRingHom_padicComplex_coe (p : ℕ) [Fact p.Prime] (σ : Gal(PadicAlgCl p/ℚ_[p]))
    (x : PadicAlgCl p) :
    MulSemiringAction.toRingHom _ ℂ_[p] σ (x : ℂ_[p]) = ((σ x : PadicAlgCl p) : ℂ_[p]) :=
  (UniformSpace.Completion.coe_smul σ x).symm

/-- `G_{ℚ_p}` fixes the constants `ℚ_p ⊆ ℂ_[p]`. -/
theorem toRingHom_padicComplex_algebraMap (p : ℕ) [Fact p.Prime] (σ : Gal(PadicAlgCl p/ℚ_[p]))
    (a : ℚ_[p]) :
    MulSemiringAction.toRingHom _ ℂ_[p] σ (algebraMap ℚ_[p] ℂ_[p] a) = algebraMap ℚ_[p] ℂ_[p] a :=
  smul_algebraMap σ a

/-- `G_{ℚ_p}` acts on `ℂ_[p]` by isometries. -/
theorem norm_toRingHom_padicComplex (p : ℕ) [Fact p.Prime] (σ : Gal(PadicAlgCl p/ℚ_[p]))
    (x : ℂ_[p]) : ‖MulSemiringAction.toRingHom _ ℂ_[p] σ x‖ = ‖x‖ := by
  change ‖σ • x‖ = ‖x‖
  induction x using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_eq (continuous_const_smul σ).norm continuous_norm
  | ih a =>
    rw [← UniformSpace.Completion.coe_smul, PadicComplex.norm_extends, PadicComplex.norm_extends,
      AlgEquiv.smul_def, NormedAlgebra.norm_eq_spectralNorm ℚ_[p],
      NormedAlgebra.norm_eq_spectralNorm ℚ_[p], ← spectralNorm_eq_of_equiv]

/-- The trivial representation is unipotent. -/
theorem isUnipotent_trivial (k G V : Type*) [CommRing k] [Monoid G] [AddCommGroup V]
    [Module k V] : (Representation.trivial k G V).IsPointwiseUnipotent :=
  fun _ => ⟨1, by rw [pow_one, sub_eq_zero]; rfl⟩

/-- For `G` generated by `h` (Fontaine's infinite cyclic case): unipotent iff `ρ(h)` is. -/
theorem isUnipotent_iff_of_forall_mem_zpowers {k G V : Type*} [CommRing k] [Group G]
    [AddCommGroup V] [Module k V] (ρ : Representation k G V) (h : G)
    (hh : ∀ g : G, g ∈ Subgroup.zpowers h) : ρ.IsPointwiseUnipotent ↔ IsNilpotent (ρ h - 1) := by
  refine ⟨fun hρ => hρ h, fun hn g => ?_⟩
  have hpow (m : ℕ) : IsNilpotent (ρ (h ^ m) - 1) := by
    rw [map_pow, ← geom_sum_mul]
    exact Commute.isNilpotent_mul_left (Commute.sum_left _ _ _ fun i _ =>
      ((Commute.refl (ρ h)).sub_right (Commute.one_right _)).pow_left i) hn
  obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 (hh g)
  cases n with
  | ofNat m => rw [Int.ofNat_eq_natCast, zpow_natCast]; exact hpow m
  | negSucc m =>
    rw [zpow_negSucc]
    have hc : Commute (ρ (h ^ (m + 1))⁻¹) (ρ (h ^ (m + 1)) - 1) :=
      Commute.sub_right (by rw [Commute, SemiconjBy, ← map_mul, ← map_mul, inv_mul_cancel,
        mul_inv_cancel]) (Commute.one_right _)
    have := (hc.isNilpotent_mul_left (hpow (m + 1))).neg
    rwa [mul_sub, ← map_mul, inv_mul_cancel, map_one, mul_one, neg_sub] at this

/-- The character `n ↦ 2^n` is not unipotent. -/
theorem not_isUnipotent_twoRep : ¬ twoRep.IsPointwiseUnipotent := by
  intro hu
  obtain ⟨n, hn⟩ := hu (Multiplicative.ofAdd 1)
  have h1 : twoRep (Multiplicative.ofAdd 1) - 1 = 1 := LinearMap.ext fun v => by
    rw [LinearMap.sub_apply, twoRep_gen_apply, Module.End.one_apply]
    ring
  rw [h1, one_pow] at hn
  have := LinearMap.congr_fun hn (1 : ℚ)
  rw [Module.End.one_apply, LinearMap.zero_apply] at this
  exact one_ne_zero this

end PotentiallyAdmissibleSanity
