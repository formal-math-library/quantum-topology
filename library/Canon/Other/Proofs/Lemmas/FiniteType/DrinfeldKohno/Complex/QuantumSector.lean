import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldKohno.Complex.Assembly
import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldKohno.FormalMonodromy
import Canon.Other.Proofs.Lemmas.QuantumGroup.Exchange.CompressedLetters
import Canon.Other.Proofs.Lemmas.QuantumGroup.Exchange.PrefixLetters
import Canon.Other.Proofs.Lemmas.QuantumGroup.Exchange.SectorTensor

/-!
# The sector of a sum of simples in compressed letters

Let a sum of simples `W` be embedded in `Z`, its summands onto summands of the same weights, with
the endomorphism of `W ⊗ W` carried to an R-matrix braiding of `Z`. Then on the singular vectors
of one weight of `L ⊗ Z^{⊗N}` a word in the compressed letters is a projection onto a copy of the
sector of `W`, all endomorphisms of the copy are values of words, and the exchanges of the middle
factors act as the endomorphism at two places of the tensor power of `W`.

## Main results

* `Canon.WeightRepresentation.Summands.exists_colourSector_linearEquiv`
* `Canon.WeightRepresentation.Summands.exists_quantum_sector`
-/

noncomputable section

open CategoryTheory
open scoped TensorProduct

namespace Canon.WeightRepresentation.Summands

universe u

variable {I : Type} {D : CartanDatum I} {k : Type u} [Field k] {q : kˣ}
  {Y L Z W : WeightRepresentation D.weightLattice q} {R ι : Type}
  (S : Summands Z R) (SW : Summands W ι) {emb : ι → R} (hwt : ∀ a, S.wt (emb a) = SW.wt a)
  {j : W ⟶ Z} (hj : Function.Injective j.toLinearMap)
  (hincl : ∀ a ν, (((SW.rep a).weightSpace ν).map (SW.incl a).toLinearMap).map j.toLinearMap =
    ((S.rep (emb a)).weightSpace ν).map (S.incl (emb a)).toLinearMap)

include hwt hj hincl

/-- The sector of a sum of simples is carried onto the sector of the larger sum with the summands
of the smaller, compatibly with endomorphisms at two places. -/
theorem exists_colourSector_linearEquiv (tok : I → R) {m : ℕ} (col : Fin m → I → ℤ) (μ : I → ℤ) :
    ∃ Θ : SW.colourSector col μ ≃ₗ[k] S.sector tok m [] (Set.range emb) col μ,
      ∀ x, Z.tensorPowerEquiv m (Θ x : (Z.tensorPower m).space) =
        PiTensorProduct.map (fun _ => j.toLinearMap) (x : ⨂[k] _ : Fin m, W.space) := by
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective j.toLinearMap
    (LinearMap.ker_eq_bot.2 hj)
  set f : (⨂[k] _ : Fin m, W.space) →ₗ[k] ⨂[k] _ : Fin m, Z.space :=
    PiTensorProduct.map fun _ => j.toLinearMap
  have hf : Function.Injective f := Function.LeftInverse.injective
    (g := PiTensorProduct.map fun _ : Fin m => g) fun x => by
      rw [← LinearMap.comp_apply, ← PiTensorProduct.map_comp]
      simp [hg, PiTensorProduct.map_id]
  have himg : (SW.colourSector col μ).map f =
      (S.sector tok m [] (Set.range emb) col μ).map (Z.tensorPowerEquiv m).toLinearMap := by
    rw [map_sector_nil, colourSector, labelledSpan, Submodule.map_span]
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
    · rintro _ ⟨_, ⟨a, u, ⟨hcol, hμ⟩, hu, rfl⟩, rfl⟩
      rw [SetLike.mem_coe, PiTensorProduct.map_tprod]
      refine tprod_mem_labelledSpan (r := fun i => (emb (a i).1, (a i).2))
        ⟨fun i => ⟨_, rfl⟩, ?hperm, hμ⟩ fun i => ?hmem
      case hperm => simpa [List.map_ofFn, Function.comp_def, hwt] using hcol
      case hmem =>
        rw [← hincl]
        exact Submodule.mem_map_of_mem (hu i)
    · rintro _ ⟨a, u, ⟨hV, hcol, hμ⟩, hu, rfl⟩
      choose b hb using hV
      have hu' : ∀ i, u i ∈ (((SW.rep (b i)).weightSpace (a i).2).map
          (SW.incl (b i)).toLinearMap).map j.toLinearMap := fun i => by
        rw [hincl, hb]
        exact hu i
      choose y hy hyu using hu'
      refine Submodule.subset_span ⟨_, ⟨fun i => (b i, (a i).2), y, ⟨?_, hμ⟩, hy, rfl⟩, ?_⟩
      · simpa [List.map_ofFn, Function.comp_def, ← hwt, hb] using hcol
      · rw [PiTensorProduct.map_tprod]
        exact congrArg _ (funext hyu)
  refine ⟨((Submodule.equivMapOfInjective f hf _).trans (LinearEquiv.ofEq _ _ himg)).trans
    (Submodule.equivMapOfInjective _ (Z.tensorPowerEquiv m).injective _).symm, fun x => ?_⟩
  set y := LinearEquiv.ofEq _ _ himg (Submodule.equivMapOfInjective f hf _ x)
  exact (Submodule.coe_equivMapOfInjective_apply _ _ _ _).symm.trans
    (congrArg Subtype.val ((Submodule.equivMapOfInjective _
      (Z.tensorPowerEquiv m).injective _).apply_symm_apply y))

variable [Fintype R] (hD : D.IsFiniteType) (hq : ∀ n : ℕ, 0 < n → q ^ n ≠ 1)
  (horth : ∀ r s, r ≠ s → ∀ x, (S.proj r).toLinearMap ((S.incl s).toLinearMap x) = 0)
  (hsum : ∀ z, ∑ r, (S.incl r).toLinearMap ((S.proj r).toLinearMap z) = z)
  {tok : I → R} (htok : ∀ i, S.wt (tok i) i = 1) {η : List I} {m : ℕ} {col : Fin m → I → ℤ}
  {μ : I → ℤ} (hη : μ + (η.map D.weightLattice.root).sum = ∑ i, col i)
  {l : I → ℤ} {v : L.space} {φ : L.space →ₗ[k] k} (h : IsHighest L l v φ)
  (hd : Z.IsDeep (η.length + m + η.length + 1) l)
  (hsh : ∀ i ≤ η.length + m + η.length, ∀ ν, (Z.tensorPower i).weightSpace ν ≠ ⊥ →
    Z.IsDeep (η.length + m + η.length + 1) (l + ν))
  {κ : (I → ℤ) → (I → ℤ) → kˣ} {cZ : Z.tensor Z ⟶ Z.tensor Z} (hc : IsRMatrixBraiding κ cZ)
  {cW : W.tensor W ⟶ W.tensor W} (hcW : tensorHom j j ≫ cZ = cW ≫ tensorHom j j)
  {iL : L ⟶ Y} {iZ : Z ⟶ Y} {pL : Y ⟶ L} {pZ : Y ⟶ Z} (hL : iL ≫ pL = 𝟙 L)
  (hZ : iZ ≫ pZ = 𝟙 Z) {c : Y.tensor Y ⟶ Y.tensor Y} {c₂ : L.tensor Z ⟶ L.tensor Z}
  (hcL : tensorHom iL iZ ≫ c ≫ c = c₂ ≫ tensorHom iL iZ)
  (hcZ : tensorHom iZ iZ ≫ c = cZ ≫ tensorHom iZ iZ)
  {U : Type} {gZ : U → (Z ⟶ Z)} {d : R → U} (hgd : ∀ r, gZ (d r) = S.proj r ≫ S.incl r)
  (hg : ∀ f : Z ⟶ Z, f ∈ Submodule.span k (Set.range gZ))
  {sL : ℕ → Finset (I → ℤ)} {θ : ∀ i, (Fin i → R) → (I → ℤ) → k}
  (hθ : ∀ i ≤ η.length + m + η.length, ∀ r, Set.InjOn (θ i r) (sL i))
  (hs : ∀ i ≤ η.length + m + η.length, ∀ ν,
    singular (L.tensor (Z.tensorPower i)) (l + ν) ≠ ⊥ → ν ∈ sL i)
  (htw : ∀ i ≤ η.length + m + η.length, ∀ r ν, ∀ x ∈ singular (L.tensor (Z.tensorPower i)) (l + ν),
    (prefixTwist c (i + 1) (i + 1)).toLinearMap ((prefixIncl iL iZ i).toLinearMap
        ((tensorLeftHom L _ (prefixColour (gZ ∘ d) i r)).toLinearMap x)) =
      θ i r ν • (prefixIncl iL iZ i).toLinearMap
        ((tensorLeftHom L _ (prefixColour (gZ ∘ d) i r)).toLinearMap x))

include hD hq horth hsum htok hη h hd hsh hc hcW hL hZ hcL hcZ hgd hg hθ hs htw

/-- The word of the sector in the compressed letters projects onto a copy of the sector of `W`,
every endomorphism of which is the value of a word, and the exchanges of the middle factors act as
the endomorphism of `W ⊗ W` at two places. -/
theorem exists_quantum_sector :
    ∃ Ψ : SW.colourSector col μ →ₗ[k]
        singular (L.tensor (Z.tensorPower (η.length + m + η.length)))
          (l + ((η.map fun i => S.wt (tok i)).sum + μ + (η.map fun i => S.wt (tok i)).sum)),
      Function.Injective Ψ ∧
      IsIdempotentElem (FreeAlgebra.lift k (fun a => singularMap
          (compressedLetter iL iZ pL pZ c cZ gZ (η.length + m + η.length) a)
          (l + ((η.map fun i => S.wt (tok i)).sum + μ + (η.map fun i => S.wt (tok i)).sum)))
        (sectorWord
          (prefixWord sL θ (FreeAlgebra.ι k TwistLetter.loop)
            (TwistLetter.freePair k (η.length + m + η.length) U)
            (fun r i => TwistLetter.freePlace k (η.length + m + η.length) (d r) i))
          (fun r i => TwistLetter.freePlace k (η.length + m + η.length) (d r) i)
          S.wt tok η (Set.range emb) col μ)) ∧
      LinearMap.range Ψ = LinearMap.range (FreeAlgebra.lift k (fun a => singularMap
          (compressedLetter iL iZ pL pZ c cZ gZ (η.length + m + η.length) a)
          (l + ((η.map fun i => S.wt (tok i)).sum + μ + (η.map fun i => S.wt (tok i)).sum)))
        (sectorWord
          (prefixWord sL θ (FreeAlgebra.ι k TwistLetter.loop)
            (TwistLetter.freePair k (η.length + m + η.length) U)
            (fun r i => TwistLetter.freePlace k (η.length + m + η.length) (d r) i))
          (fun r i => TwistLetter.freePlace k (η.length + m + η.length) (d r) i)
          S.wt tok η (Set.range emb) col μ)) ∧
      (∀ f : Module.End k (SW.colourSector col μ), ∃ w, ∀ x,
        FreeAlgebra.lift k (fun a => singularMap
          (compressedLetter iL iZ pL pZ c cZ gZ (η.length + m + η.length) a)
          (l + ((η.map fun i => S.wt (tok i)).sum + μ + (η.map fun i => S.wt (tok i)).sum))) w
          (Ψ x) = Ψ (f x)) ∧
      ∀ (i : ℕ) (p p' : Fin m) (hp : p ≠ p'),
        (p : ℕ) = i → (p' : ℕ) = i + 1 → ∀ x : SW.colourSector col μ,
            ∃ hx : pairMap cW.toLinearMap hp (x : ⨂[k] _ : Fin m, W.space) ∈ SW.colourSector col μ,
          FreeAlgebra.lift k (fun a => singularMap
              (compressedLetter iL iZ pL pZ c cZ gZ (η.length + m + η.length) a)
              (l + ((η.map fun i => S.wt (tok i)).sum + μ + (η.map fun i => S.wt (tok i)).sum)))
            (TwistLetter.freePair k (η.length + m + η.length) U (η.length + i)) (Ψ x) =
            Ψ ⟨_, hx⟩ := by
  classical
  have hfus : ∀ i, ∃ J, i < η.length + m + η.length → IsFusion L (Z.tensorPower i) Z l φ J :=
    fun i => by
    by_cases hi : i < η.length + m + η.length
    · obtain ⟨J, hJ⟩ := h.exists_isFusion hD hq (hd.step i (by omega))
      exact ⟨J, fun _ => hJ⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose J hJ using hfus
  have hone : ∑ r, (gZ ∘ d) r = 𝟙 Z := by
    let lin : (Z ⟶ Z) →+ Module.End k Z.space :=
      { toFun := Hom.toLinearMap, map_zero' := rfl, map_add' := fun _ _ => rfl }
    refine hom_ext (LinearMap.ext fun z => ?_)
    change lin _ z = z
    rw [map_sum, LinearMap.sum_apply]
    simpa [lin, hgd] using hsum z
  have hπ := isPrefixIdempotent_compressedPrefixWord hZ hL hcL hcZ hone (l := l)
    (n := η.length + m + η.length) hθ hs htw
  obtain ⟨Θ, hΘ⟩ := S.exists_colourSector_linearEquiv SW hwt hj hincl tok col μ
  obtain ⟨Ψ, hinj, hidem, hrange, hfull, hbraid⟩ := S.exists_sector_letters tok hD hq horth hsum
    h hd hsh hc hJ hπ htok hη rfl
    (singularMap (prefixLoop iL iZ pL pZ c (η.length + m + η.length))
      (l + ((η.map fun i => S.wt (tok i)).sum + μ + (η.map fun i => S.wt (tok i)).sum)))
    hgd hg (V := Set.range emb) fun i hi ν => prefixWord_singular_eq_prefixLift hZ hi ν _
  have hval : ∀ ν₀, (fun a => singularMap
      (compressedLetter iL iZ pL pZ c cZ gZ (η.length + m + η.length) a) ν₀) =
      TwistLetter.value (singularMap (prefixLoop iL iZ pL pZ c (η.length + m + η.length)) ν₀)
        (singularPair L cZ (η.length + m + η.length) ν₀)
        (fun u => singularPlace L (gZ u) (η.length + m + η.length) ν₀) :=
    fun ν₀ => funext fun a => singularMap_compressedLetter a ν₀
  simp only [hval]
  refine ⟨Ψ ∘ₗ Θ.toLinearMap, hinj.comp Θ.injective, hidem, ?_, fun f => ?_,
    fun i p p' hp hpi hpi' x => ?_⟩
  · rw [LinearMap.range_comp, LinearEquiv.range, Submodule.map_top]
    exact hrange
  · obtain ⟨w, hw⟩ := hfull (Θ.conj f)
    exact ⟨w, fun x => by simp [hw]⟩
  · have him : i + 1 < m := by omega
    set y : S.sector tok m [] (Set.range emb) col μ :=
      ⟨(powerPair cZ m i him).toLinearMap (Θ x), S.powerPair_mem_sector tok hc him (Θ x).2⟩
    obtain ⟨g, hg'⟩ := LinearMap.exists_leftInverse_of_injective j.toLinearMap
      (LinearMap.ker_eq_bot.2 hj)
    have e : ∀ z : SW.colourSector col μ, (z : ⨂[k] _ : Fin m, W.space) =
        PiTensorProduct.map (fun _ => g)
          (Z.tensorPowerEquiv m (Θ z : (Z.tensorPower m).space)) := fun z => by
      rw [hΘ, ← LinearMap.comp_apply, ← PiTensorProduct.map_comp]
      simp [hg', PiTensorProduct.map_id]
    have key : Z.tensorPowerEquiv m (y : (Z.tensorPower m).space) =
        PiTensorProduct.map (fun _ => j.toLinearMap)
          (pairMap cW.toLinearMap hp (x : ⨂[k] _ : Fin m, W.space)) := by
      refine
        (LinearMap.congr_fun (tensorPowerEquiv_powerPair cZ m i him p p' hp hpi hpi') _).trans ?_
      rw [LinearMap.comp_apply, LinearEquiv.coe_coe, hΘ]
      exact (LinearMap.congr_fun (FiniteType.KZ.map_comp_pairMap
        (congrArg Hom.toLinearMap hcW).symm hp) _).symm
    have hx' : (Θ.symm y : ⨂[k] _ : Fin m, W.space) = pairMap cW.toLinearMap hp x := by
      rw [e, LinearEquiv.apply_symm_apply, key, ← LinearMap.comp_apply,
        ← PiTensorProduct.map_comp]
      simp [hg', PiTensorProduct.map_id]
    refine ⟨hx' ▸ (Θ.symm y).2, ?_⟩
    have hi : η.length + i < η.length + m + η.length - 1 := by omega
    rw [TwistLetter.freePair, dif_pos hi]
    refine (hbraid i him hi (Θ x)).trans (congrArg Ψ ?_)
    rw [← Θ.symm.injective.eq_iff]
    exact Subtype.ext (hx'.trans (by rw [LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]))

end Canon.WeightRepresentation.Summands

end
