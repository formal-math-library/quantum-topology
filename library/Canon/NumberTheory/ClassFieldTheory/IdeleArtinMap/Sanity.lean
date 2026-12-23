import Canon.NumberTheory.ClassFieldTheory.IdeleArtinMap

noncomputable section

open IsDedekindDomain HeightOneSpectrum

attribute [local instance] HeightOneSpectrum.adicCompletionValuativeRel

namespace NumberField

variable (K : Type*) [Field K] [NumberField K]

/-- A number field has a finite prime: `𝓞_K` is not a field, so a maximal ideal is nonzero. -/
theorem nonempty_heightOneSpectrum_ringOfIntegers : Nonempty (HeightOneSpectrum (𝓞 K)) := by
  obtain ⟨M, hM⟩ := Ideal.exists_maximal (𝓞 K)
  exact ⟨⟨M, hM.isPrime,
    Ring.ne_bot_of_isMaximal_of_not_isField hM (RingOfIntegers.not_isField K)⟩⟩

/-- `K` is embedded in `I_K`: the diagonal map `K^× → I_K` is injective.
Catalogue: nt-con-idele-group. -/
theorem IdeleGroup.principal_injective : Function.Injective (IdeleGroup.principal K) := by
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace K))
  intro x y h
  exact Units.ext ((algebraMap K w.Completion).injective
    (congrArg (fun a : IdeleGroup K => ((a.1 w : (w.Completion)ˣ) : w.Completion)) h))

/-- The class of a principal idèle `(x, x, …)`, `x ∈ K^×`, is trivial in `C_K`.
Catalogue: nt-def-idele-class-group-2. -/
theorem IdeleClassGroup.mk_principal (x : Kˣ) :
    (QuotientGroup.mk (IdeleGroup.principal K x) : IdeleClassGroup K) = 1 :=
  (QuotientGroup.eq_one_iff _).2 ⟨x, rfl⟩

/-- The idèle equal to `-1` at every infinite place and to `1` at every finite prime. -/
def negOneAtInfinity : IdeleGroup K := Prod.mk (β := FiniteIdeleGroup K) (fun _ => -1) 1

/-- The idèle `(-1, …, -1; 1, 1, …)`, of content `1`, has nontrivial class in `C_K`: `C_K` is
not `I_K / I^1`, nor the trivial group.
Catalogue: nt-def-idele-class-group-2. -/
theorem IdeleClassGroup.mk_negOneAtInfinity_ne_one :
    (QuotientGroup.mk (negOneAtInfinity K) : IdeleClassGroup K) ≠ 1 := by
  intro h
  obtain ⟨x, hx⟩ := (QuotientGroup.eq_one_iff _).1 h
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace K))
  obtain ⟨v⟩ := nonempty_heightOneSpectrum_ringOfIntegers K
  have h1 : algebraMap K w.Completion (x : K) = algebraMap K w.Completion (-1) := by
    rw [map_neg, map_one]
    exact congrArg (fun a : IdeleGroup K => ((a.1 w : (w.Completion)ˣ) : w.Completion)) hx
  have h2 : algebraMap K (v.adicCompletion K) (x : K) = algebraMap K (v.adicCompletion K) 1 := by
    rw [map_one]
    exact congrArg
      (fun a : IdeleGroup K => ((a.2.1 v : (v.adicCompletion K)ˣ) : v.adicCompletion K)) hx
  have h3 : (-1 : K) = 1 :=
    ((algebraMap K w.Completion).injective h1).symm.trans
      ((algebraMap K (v.adicCompletion K)).injective h2)
  exact absurd h3 (by norm_num)

section ValuativeRel

variable {K}

/-- Under `adicCompletionValuativeRel` the relation on `K_v` is nontrivial: its value group has an
element other than `0` and `1` (the class of a uniformiser).
Catalogue: nt-con-global-artin-map. -/
theorem _root_.IsDedekindDomain.HeightOneSpectrum.isNontrivial_adicCompletion
    (v : HeightOneSpectrum (𝓞 K)) : ValuativeRel.IsNontrivial (v.adicCompletion K) := by
  have : (Valued.v : Valuation (v.adicCompletion K) _).Compatible :=
    Valuation.Compatible.ofValuation _
  rw [ValuativeRel.isNontrivial_iff_isNontrivial (Valued.v : Valuation (v.adicCompletion K) _)]
  obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer K
  refine ⟨⟨(π : v.adicCompletion K), ?_, ?_⟩⟩ <;>
    rw [valuedAdicCompletion_eq_valuation', hπ] <;> decide

/-- Under `adicCompletionValuativeRel` the completion topology of `K_v` is the valuative topology
of the relation: the neighbourhoods of `x` are the sets containing some `x + {z | z <ᵥ γ}`.
Catalogue: nt-con-global-artin-map. -/
theorem _root_.IsDedekindDomain.HeightOneSpectrum.isValuativeTopology_adicCompletion
    (v : HeightOneSpectrum (𝓞 K)) : IsValuativeTopology (v.adicCompletion K) where
  mem_nhds_iff {s x} := by
    have : (Valued.v : Valuation (v.adicCompletion K) _).Compatible :=
      Valuation.Compatible.ofValuation _
    simp only [Set.image_add_left, Valued.mem_nhds]
    let e := ValuativeRel.ValueGroupWithZero.orderMonoidIso
      (Valued.v : Valuation (v.adicCompletion K) _)
    apply e.unitsCongr.symm.exists_congr fun a ↦ ?_
    simp [-OrderMonoidIso.val_unitsCongr_symm_apply, OrderMonoidIso.unitsCongr_symm_apply,
      e.lt_symm_apply, e, ← Valuation.restrict_def, sub_eq_neg_add]

/-- Under `adicCompletionValuativeRel` a uniformiser `π` of `K` at `v` (`v(π) = exp(-1)`) is
strictly below `1` and not below `0` in `K_v`: `π <ᵥ 1` and `¬ π ≤ᵥ 0`.
Catalogue: nt-con-global-artin-map. -/
theorem _root_.IsDedekindDomain.HeightOneSpectrum.uniformizer_vlt_one_and_not_vle_zero
    (v : HeightOneSpectrum (𝓞 K)) {π : K} (hπ : v.valuation K π = WithZero.exp (-1)) :
    (π : v.adicCompletion K) <ᵥ 1 ∧ ¬ (π : v.adicCompletion K) ≤ᵥ 0 := by
  have : (Valued.v : Valuation (v.adicCompletion K) _).Compatible :=
    Valuation.Compatible.ofValuation _
  rw [(Valued.v : Valuation (v.adicCompletion K) _).vlt_one_iff,
    (Valued.v : Valuation (v.adicCompletion K) _).vle_iff_le, map_zero,
    valuedAdicCompletion_eq_valuation', hπ]
  decide

end ValuativeRel

namespace IdeleGroup

variable {K}

/-- `ι_w a` is `a` at the infinite place `w`, `1` at every other infinite place, and `1` on the
finite part.
Catalogue: nt-con-global-artin-map. -/
theorem ofInfinitePlace_components (w : InfinitePlace K) (a : (w.Completion)ˣ) :
    (ofInfinitePlace w a).1 w = a ∧ (∀ w' ≠ w, (ofInfinitePlace w a).1 w' = 1) ∧
      (ofInfinitePlace w a).2 = 1 := by
  refine ⟨?_, fun w' hw' => ?_, rfl⟩
  · classical
    change (MonoidHom.mulSingle (fun u : InfinitePlace K => (u.Completion)ˣ) w a) w = a
    simp only [MonoidHom.mulSingle_apply]
    convert Pi.mulSingle_eq_same (M := fun u : InfinitePlace K => (u.Completion)ˣ) w a
  · classical
    change (MonoidHom.mulSingle (fun u : InfinitePlace K => (u.Completion)ˣ) w a) w' = 1
    simp only [MonoidHom.mulSingle_apply]
    convert Pi.mulSingle_eq_of_ne (M := fun u : InfinitePlace K => (u.Completion)ˣ) hw' a

/-- `ι_v a` is `a` at the finite prime `v`, `1` at every other finite prime, and `1` at every
infinite place.
Catalogue: nt-con-global-artin-map. -/
theorem ofFinitePlace_components (v : HeightOneSpectrum (𝓞 K)) (a : (v.adicCompletion K)ˣ) :
    (ofFinitePlace v a).2.1 v = a ∧ (∀ v' ≠ v, (ofFinitePlace v a).2.1 v' = 1) ∧
      (ofFinitePlace v a).1 = 1 := by
  refine ⟨?_, fun v' hv' => ?_, rfl⟩
  · classical
    change (Pi.mulSingle v a : ∀ u : HeightOneSpectrum (𝓞 K), (u.adicCompletion K)ˣ) v = a
    convert Pi.mulSingle_eq_same
      (M := fun u : HeightOneSpectrum (𝓞 K) => (u.adicCompletion K)ˣ) v a
  · classical
    change (Pi.mulSingle v a : ∀ u : HeightOneSpectrum (𝓞 K), (u.adicCompletion K)ˣ) v' = 1
    convert Pi.mulSingle_eq_of_ne
      (M := fun u : HeightOneSpectrum (𝓞 K) => (u.adicCompletion K)ˣ) hv' a

namespace GlobalArtinMap

variable (ψ : GlobalArtinMap K)

/-- At a complex place `w`, `ψ_K` is trivial on `K_w^× ⊆ I_K`.
Catalogue: nt-con-global-artin-map. -/
theorem map_ofInfinitePlace_of_isComplex {w : InfinitePlace K} (hw : w.IsComplex)
    (a : (w.Completion)ˣ) : ψ.toMonoidHom (ofInfinitePlace w a) = 1 := by
  obtain ⟨τ, -, h⟩ := ψ.map_ofInfinitePlace w
  exact AlgEquiv.ext fun x => τ.injective
    ((h a x).2 fun hw' => absurd hw' (InfinitePlace.not_isReal_iff_isComplex.2 hw))

/-- At a real place `w`, `ψ_K` is trivial on the positive units of `K_w = ℝ`.
Catalogue: nt-con-global-artin-map. -/
theorem map_ofInfinitePlace_of_mem_unitsPos {w : InfinitePlace K} (hw : w.IsReal)
    {a : (w.Completion)ˣ} (ha : a ∈ InfinitePlace.Completion.unitsPos hw) :
    ψ.toMonoidHom (ofInfinitePlace w a) = 1 := by
  obtain ⟨τ, -, h⟩ := ψ.map_ofInfinitePlace w
  exact AlgEquiv.ext fun x => τ.injective ((h a x).2 fun _ => ha)

/-- At a finite prime `v`, `ψ_K(a) = 1` for every `a ∈ K_v^×` with `φ_v(a) = 1`: the local
component of `ψ_K` factors through the local Artin map.
Catalogue: nt-con-global-artin-map. -/
theorem map_ofFinitePlace_eq_one (v : HeightOneSpectrum (𝓞 K))
    [IsNonarchimedeanLocalField (v.adicCompletion K)] {a : (v.adicCompletion K)ˣ}
    (ha : (ψ.localArtinMap v).toMonoidHom a = 1) : ψ.toMonoidHom (ofFinitePlace v a) = 1 := by
  obtain ⟨τ, -, h⟩ := ψ.map_ofFinitePlace v
  refine AlgEquiv.ext fun x => τ.injective ?_
  obtain ⟨y, hy, hy'⟩ := h a x
  rw [← hy', ha]
  exact hy

include ψ in
/-- A `ψ_K` carries a local Artin map `φ_v` at every finite prime `v` with `K_v` a local field:
inhabiting `GlobalArtinMap K` at any `K` is at least local class field theory at each `K_v`.
Catalogue: nt-con-global-artin-map. -/
theorem nonempty_localArtinMap (v : HeightOneSpectrum (𝓞 K))
    [IsNonarchimedeanLocalField (v.adicCompletion K)] :
    Nonempty (IsNonarchimedeanLocalField.LocalArtinMap (v.adicCompletion K)
      (SeparableClosure (v.adicCompletion K))) :=
  ⟨ψ.localArtinMap v⟩

end GlobalArtinMap

end IdeleGroup

end NumberField

end
