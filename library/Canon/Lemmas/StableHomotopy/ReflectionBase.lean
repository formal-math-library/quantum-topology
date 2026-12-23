import Canon.Lemmas.SymmetryType.SignKernel

/-!
# The orbit space of the universal bundle with signs

Let `ε : Γ → {±1}` be continuous and onto, with kernel `K`. The orbit space of `Γ` in `E Γ × {±1}`
is a classifying space of `K`: it is homotopy equivalent to the base `B K` of the universal bundle
of `K`.

## Main statements

* `StiefelThom.nonempty_homotopyEquiv_base_ker`.
-/

open scoped unitInterval

namespace StiefelThom

variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] {ε : Γ →* ℤˣ}

/-- The orbit space of `Γ` in `E Γ × {±1}` is homotopy equivalent to the base of the universal
bundle of the kernel of the sign. -/
theorem nonempty_homotopyEquiv_base_ker (hεc : Continuous ε) (hε : Function.Surjective ε) :
    Nonempty (ContinuousMap.HomotopyEquiv
      (MulAction.orbitRel.Quotient Γ (ReflectionJoin ε (MonoidHom.id Γ)))
      (MilnorJoin.Base ε.ker)) := by
  let K := ε.ker
  let E := ReflectionJoin ε (MonoidHom.id Γ)
  let pr : E → MulAction.orbitRel.Quotient Γ E := Quotient.mk _
  have hprc : Continuous pr := continuous_quotient_mk'
  have hpr : ∀ (γ : Γ) (p : E), pr (γ • p) = pr p := fun γ p => Quotient.sound ⟨γ, rfl⟩
  have hpKc : Continuous (MilnorJoin.proj K) := continuous_quotient_mk'
  have hpK : ∀ (k : K) (e : MilnorJoin.Point K), MilnorJoin.proj K (k • e) = MilnorJoin.proj K e :=
    fun k e => Quotient.sound ⟨k, rfl⟩
  -- equivariant maps between `E Γ` and `E K`, inverse up to equivariant homotopy
  obtain ⟨R, hR⟩ := MilnorJoin.exists_map_ker hεc (i := MonoidHom.id Γ)
    (r := ContinuousMap.id (MilnorJoin.Point Γ)) fun _ _ => rfl
  let j : K →* Γ := K.subtype
  have hjc : Continuous (MilnorJoin.mapFun j) := MilnorJoin.continuous_mapFun continuous_subtype_val
  obtain ⟨h, hhc, hh, h0, h1⟩ := MilnorJoin.exists_equivariant_homotopy (P := MilnorJoin.Point Γ) j
    (hjc.comp R.continuous) continuous_id
    (fun k e => (congrArg (MilnorJoin.mapFun j) (hR k e)).trans (MilnorJoin.mapFun_smul j k _))
    fun _ _ => rfl
  obtain ⟨h', hhc', hh', h0', h1'⟩ := MilnorJoin.exists_equivariant_homotopy
    (P := MilnorJoin.Point K) (MonoidHom.id K) (R.continuous.comp hjc) continuous_id
    (fun k e => (congrArg R (MilnorJoin.mapFun_smul j k e)).trans (hR k _)) fun _ _ => rfl
  -- the sheet `1`, and the point of this sheet in the orbit of a point
  let τ : ℤˣ → Γ := signLift hε
  have hτ : ∀ s, ε (τ s) = s := map_signLift hε
  let u : E → MilnorJoin.Point Γ := fun p => (τ p.2)⁻¹ • p.1
  have huc : Continuous u :=
    ((continuous_of_discreteTopology (f := fun s => (τ s)⁻¹)).comp continuous_snd).smul
      continuous_fst
  have hu : ∀ (γ : Γ) (p : E), ∃ k : K, u (γ • p) = k • u p := fun γ p => by
    refine ⟨⟨(τ (ε γ * p.2))⁻¹ * γ * τ p.2, ?_⟩, ?_⟩
    · rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, hτ, hτ, mul_assoc, inv_mul_cancel]
    · show (τ (ε γ * p.2))⁻¹ • γ • p.1 = ((τ (ε γ * p.2))⁻¹ * γ * τ p.2) • (τ p.2)⁻¹ • p.1
      rw [smul_smul, smul_smul, mul_inv_cancel_right]
  let v : MilnorJoin.Point Γ → E := fun e => (e, 1)
  have hvc : Continuous v := continuous_id.prodMk continuous_const
  have hv : ∀ (k : K) e, pr (v (k • e)) = pr (v e) := fun k e =>
    (congrArg pr (Prod.ext rfl ((mul_one (ε k)).trans k.2).symm :
      v (k • e) = (k : Γ) • v e)).trans (hpr k _)
  have hvu : ∀ p, pr (v (u p)) = pr p := fun p => by
    refine (congrArg pr (Prod.ext rfl ?_ : v (u p) = (τ p.2)⁻¹ • p)).trans (hpr (τ p.2)⁻¹ p)
    show (1 : ℤˣ) = ε (τ p.2)⁻¹ * p.2
    rw [map_inv, hτ, inv_mul_cancel]
  have huv : ∀ e : MilnorJoin.Point Γ, ∃ k : K, u (v e) = k • e := fun e =>
    ⟨⟨(τ 1)⁻¹, by rw [MonoidHom.mem_ker, map_inv, hτ, inv_one]⟩, rfl⟩
  let F : C(MulAction.orbitRel.Quotient Γ E, MilnorJoin.Base K) :=
    ⟨Quotient.lift (fun p => MilnorJoin.proj K (R (u p))) (by
      rintro _ p ⟨γ, rfl⟩
      obtain ⟨k, hk⟩ := hu γ p
      exact (congrArg (fun e => MilnorJoin.proj K (R e)) hk).trans
        ((congrArg (MilnorJoin.proj K) (hR k _)).trans (hpK k _))),
      Continuous.quotient_lift (hpKc.comp (R.continuous.comp huc)) _⟩
  let G : C(MilnorJoin.Base K, MulAction.orbitRel.Quotient Γ E) :=
    ⟨Quotient.lift (fun e => pr (v (MilnorJoin.mapFun j e))) (by
      rintro _ e ⟨k, rfl⟩
      exact (congrArg (fun e => pr (v e)) (MilnorJoin.mapFun_smul j k e)).trans (hv k _)),
      Continuous.quotient_lift (hprc.comp (hvc.comp hjc)) _⟩
  refine ⟨⟨F, G, ⟨⟨⟨fun a => Quotient.lift (fun p => pr (v (h (u p, a.1)))) ?_ a.2, ?_⟩, ?_, ?_⟩⟩,
    ⟨⟨⟨fun a => Quotient.lift (fun e => MilnorJoin.proj K (h' (e, a.1))) ?_ a.2, ?_⟩, ?_, ?_⟩⟩⟩⟩
  · rintro _ p ⟨γ, rfl⟩
    obtain ⟨k, hk⟩ := hu γ p
    exact (congrArg (fun e => pr (v (h (e, a.1)))) hk).trans
      ((congrArg (fun e => pr (v e)) (hh a.1 k _)).trans (hv k _))
  · exact isQuotientMap_quotient_mk'.continuous_lift_prod_right
      (hprc.comp (hvc.comp (hhc.comp ((huc.comp continuous_snd).prodMk continuous_fst))))
  · intro b
    induction b using Quotient.inductionOn with
    | _ p => exact congrArg (fun e => pr (v e)) (h0 (u p))
  · intro b
    induction b using Quotient.inductionOn with
    | _ p => exact (congrArg (fun e => pr (v e)) (h1 (u p))).trans (hvu p)
  · rintro _ e ⟨k, rfl⟩
    exact (congrArg (MilnorJoin.proj K) (hh' a.1 k e)).trans (hpK k _)
  · exact isQuotientMap_quotient_mk'.continuous_lift_prod_right
      (hpKc.comp (hhc'.comp (continuous_snd.prodMk continuous_fst)))
  · intro b
    induction b using Quotient.inductionOn with
    | _ e =>
      obtain ⟨k, hk⟩ := huv (MilnorJoin.mapFun j e)
      refine (congrArg (MilnorJoin.proj K) (h0' e)).trans (Eq.symm ?_)
      exact (congrArg (fun e => MilnorJoin.proj K (R e)) hk).trans
        ((congrArg (MilnorJoin.proj K) (hR k _)).trans (hpK k _))
  · intro b
    induction b using Quotient.inductionOn with
    | _ e => exact congrArg (MilnorJoin.proj K) (h1' e)

end StiefelThom
