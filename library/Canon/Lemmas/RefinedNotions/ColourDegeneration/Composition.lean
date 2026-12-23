/-
Degenerations of weight modules: direct sums, composition, submodules.
-/
import Canon.Lemmas.RefinedNotions.ColourDegeneration.Structure
import Canon.Lemmas.QuantumGroup.UnrolledDecomposition
import Canon.Lemmas.QuantumGroup.UnrolledProjective

/-!
# Degenerations of weight modules: how to make them

Degenerations of weight modules of the unrolled quantum group of `sl(2)` compose, and the direct sum
of two degenerations is one. Every weight module degenerates to the direct sum of a submodule and of
the quotient by it: in a basis of weight vectors the action is by block matrices, and multiplication
of the quotient by larger and larger numbers makes the block off the diagonal tend to zero.

## Main definitions

* `RefinedNotions.ColourDegeneration.prod V W`: the direct sum of two weight modules.
* `RefinedNotions.ColourDegeneration.Degeneration.prodMap`: the direct sum of two degenerations.

## Main results

* `RefinedNotions.ColourDegeneration.Degeneration.trans`: degenerations compose.
* `RefinedNotions.ColourDegeneration.Degeneration.of_exact`: a weight module degenerates to the direct
  sum of a submodule and of its quotient.
-/

open CategoryTheory QuantumGroup UnrolledSl2 Filter
open scoped Topology

namespace RefinedNotions.ColourDegeneration

variable {r : ℕ}

/-- The direct sum of two weight modules is a weight module. -/
theorem isWeightModule_prod (V W : WeightModuleB r) : isWeightModule r
    { V := V.obj.V × W.obj.V, ρ := Hopf.prodRep V.obj.ρ W.obj.ρ } := by
  obtain ⟨ι, _, b, wt, hb, -⟩ := exists_weightBasis V.obj.ρ V.property.1 V.property.2.1
  obtain ⟨κ, _, c, wt', hc, -⟩ := exists_weightBasis W.obj.ρ W.property.1 W.property.2.1
  refine ⟨Module.End.iSup_eigenspace_eq_top_of_basis _ (b.prod c) (Sum.elim wt wt') ?_,
    fun μ v hv => ?_, ?_, ?_⟩
  · rintro (i | j)
    · simp [hb]
    · simp [hc]
  · exact Prod.ext (V.K_apply (congrArg Prod.fst hv)) (W.K_apply (congrArg Prod.snd hv))
  · rw [← map_pow, Hopf.prodRep_apply, map_pow, map_pow, V.E_pow, W.E_pow]
    rfl
  · rw [← map_pow, Hopf.prodRep_apply, map_pow, map_pow, V.F_pow, W.F_pow]
    rfl

/-- The direct sum of two weight modules. -/
noncomputable def prod (V W : WeightModuleB r) : WeightModuleB r :=
  ⟨{ V := V.obj.V × W.obj.V, ρ := Hopf.prodRep V.obj.ρ W.obj.ρ }, isWeightModule_prod V W⟩

/-- The summands of a direct sum may be exchanged. -/
noncomputable def prodLeftComm (U V W : WeightModuleB r) :
    prod U (prod V W) ≅ prod V (prod U W) :=
  (isWeightModule r).isoMk (Hopf.FDRep.isoOfLinearEquiv
    { toFun := fun x => (x.2.1, x.1, x.2.2)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun x => (x.2.1, x.1, x.2.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } fun _ => rfl)

/-- The direct sums of linear maps that converge do so. -/
theorem ConvergesTo.prodMap {V V' W W' : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W]
    [Module ℂ W] [AddCommGroup V'] [Module ℂ V'] [AddCommGroup W'] [Module ℂ W']
    {A : ℕ → V →ₗ[ℂ] V'} {B : V →ₗ[ℂ] V'} {A' : ℕ → W →ₗ[ℂ] W'} {B' : W →ₗ[ℂ] W'}
    (h : ConvergesTo A B) (h' : ConvergesTo A' B') :
    ConvergesTo (fun n => (A n).prodMap (A' n)) (B.prodMap B') := fun v φ => by
  have key : ∀ x : V' × W', φ x = (φ ∘ₗ LinearMap.inl ℂ _ _) x.1 + (φ ∘ₗ LinearMap.inr ℂ _ _) x.2 :=
    fun x => by simp [← map_add]
  simp only [key]
  exact (h v.1 _).add (h' v.2 _)

namespace Degeneration

variable {V V' W W' X : WeightModuleB r}

/-- Degenerations of the summands give one of the direct sum. -/
noncomputable def prodMap (d : Degeneration V V') (d' : Degeneration W W') :
    Degeneration (prod V W) (prod V' W') where
  equiv n := (d.equiv n).prodCongr (d'.equiv n)
  conj_H n := congrArg₂ LinearMap.prodMap (d.conj_H n) (d'.conj_H n)
  tendsto_E :=
    have h := d.tendsto_E.prodMap d'.tendsto_E
    fun v φ => h v φ
  tendsto_F :=
    have h := d.tendsto_F.prodMap d'.tendsto_F
    fun v φ => h v φ

/-- If finitely many maps `A i`, carried over by the isomorphisms `e n`, converge to maps `B i`, and
these, carried over by the isomorphisms `e' n`, to maps `C i`, then the maps `A i` converge to the
maps `C i`, carried over by compositions of the `e' n` with suitable `e m`. -/
theorem exists_forall_convergesTo {V W X ι : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W]
    [Module ℂ W] [AddCommGroup X] [Module ℂ X] [Module.Finite ℂ X] [Finite ι]
    {e : ℕ → V ≃ₗ[ℂ] W} {e' : ℕ → W ≃ₗ[ℂ] X} {A : ι → V →ₗ[ℂ] V} {B : ι → W →ₗ[ℂ] W}
    {C : ι → X →ₗ[ℂ] X} (h : ∀ i, ConvergesTo (fun n => (e n).conj (A i)) (B i))
    (h' : ∀ i, ConvergesTo (fun n => (e' n).conj (B i)) (C i)) :
    ∃ m : ℕ → ℕ, ∀ i, ConvergesTo (fun n => (e (m n) ≪≫ₗ e' n).conj (A i)) (C i) := by
  let b := Module.finBasis ℂ X
  have key : ∀ n, ∀ᶠ k in atTop, ∀ i j l,
      ‖b.coord j ((e k ≪≫ₗ e' n).conj (A i) (b l)) - b.coord j ((e' n).conj (B i) (b l))‖ <
        ((n : ℝ) + 1)⁻¹ := fun n => by
    simp only [eventually_all]
    intro i j l
    have h1 := h i ((e' n).symm (b l)) (b.coord j ∘ₗ (e' n).toLinearMap)
    have h2 := (tendsto_iff_norm_sub_tendsto_zero.1 h1).eventually
      (gt_mem_nhds (show (0 : ℝ) < ((n : ℝ) + 1)⁻¹ by positivity))
    exact h2
  choose m hm using fun n => (key n).exists
  refine ⟨m, fun i => ConvergesTo.of_basis b b fun l j => ?_⟩
  have h0 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have h1 := squeeze_zero_norm (fun n => (hm n i j l).le) h0
  simpa using h1.add (h' i (b l) (b.coord j))

/-- Degenerations compose. -/
theorem trans (d : Degeneration V W) (d' : Degeneration W X) : Nonempty (Degeneration V X) := by
  obtain ⟨m, hm⟩ := exists_forall_convergesTo (ι := Bool) (e := d.equiv) (e' := d'.equiv)
    (A := fun i => bif i then V.obj.ρ E else V.obj.ρ F)
    (B := fun i => bif i then W.obj.ρ E else W.obj.ρ F)
    (C := fun i => bif i then X.obj.ρ E else X.obj.ρ F)
    (Bool.rec d.tendsto_F d.tendsto_E) (Bool.rec d'.tendsto_F d'.tendsto_E)
  exact ⟨{ equiv := fun n => d.equiv (m n) ≪≫ₗ d'.equiv n
           conj_H := fun n => by
            rw [← d'.conj_H n, ← d.conj_H (m n)]
            rfl
           tendsto_E := hm true
           tendsto_F := hm false }⟩

/-- A weight module `W` degenerates to the direct sum of a submodule `V` and of the quotient `X` by
it. -/
theorem of_exact (i : V.obj.V →ₗ[ℂ] W.obj.V) (p : W.obj.V →ₗ[ℂ] X.obj.V)
    (hi : ∀ a v, W.obj.ρ a (i v) = i (V.obj.ρ a v)) (hp : ∀ a w, X.obj.ρ a (p w) = p (W.obj.ρ a w))
    (hinj : Function.Injective i) (hsurj : Function.Surjective p)
    (hex : LinearMap.range i = LinearMap.ker p) : Nonempty (Degeneration W (prod V X)) := by
  obtain ⟨ι, _, c, wt, hc, -⟩ := exists_weightBasis X.obj.ρ X.property.1 X.property.2.1
  choose b hb hpb using fun j => Module.End.exists_eigenvector_of_surjective
    (fun w => (hp H w).symm) W.iSup_eigenspace hsurj (hc j)
  let s : X.obj.V →ₗ[ℂ] W.obj.V := c.constr ℂ b
  have hs : ∀ j, s (c j) = b j := c.constr_basis ℂ b
  have hps : ∀ x, p (s x) = x := LinearMap.congr_fun (f := p ∘ₗ s) (g := LinearMap.id)
    (c.ext fun j => by rw [LinearMap.comp_apply, hs, hpb, LinearMap.id_apply])
  have hsH : ∀ x, W.obj.ρ H (s x) = s (X.obj.ρ H x) :=
    LinearMap.congr_fun (f := W.obj.ρ H ∘ₗ s) (g := s ∘ₗ X.obj.ρ H)
      (c.ext fun j => by rw [LinearMap.comp_apply, LinearMap.comp_apply, hc, map_smul, hs, hb])
  have hpi : ∀ v, p (i v) = 0 := fun v => LinearMap.mem_ker.1 (hex ▸ LinearMap.mem_range_self i v)
  let e : (V.obj.V × X.obj.V) ≃ₗ[ℂ] W.obj.V := LinearEquiv.ofBijective (i.coprod s) (by
    refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun w => ?_⟩
    · rw [LinearMap.coprod_apply] at hx
      have h2 : x.2 = 0 := by simpa [hpi, hps] using congrArg p hx
      rw [h2, map_zero, add_zero] at hx
      exact Prod.ext (hinj (hx.trans (map_zero i).symm)) h2
    · obtain ⟨v, hv⟩ : w - s (p w) ∈ LinearMap.range i := by
        rw [hex, LinearMap.mem_ker, map_sub, hps, sub_self]
      exact ⟨(v, p w), by rw [LinearMap.coprod_apply, hv, sub_add_cancel]⟩)
  have he : ∀ x : V.obj.V × X.obj.V, e x = i x.1 + s x.2 := fun _ => rfl
  have hei : ∀ v, e.symm (i v) = (v, 0) := fun v => e.symm_apply_eq.2 (by
    rw [he, map_zero, add_zero])
  have hep : ∀ w, (e.symm w).2 = p w := fun w => by
    obtain ⟨x, rfl⟩ := e.surjective w
    rw [e.symm_apply_apply, he, map_add, hpi, hps, zero_add]
  let u (a : UnrolledSl2 ℂ (rootQ r)) : X.obj.V →ₗ[ℂ] V.obj.V :=
    LinearMap.fst ℂ _ _ ∘ₗ e.symm.toLinearMap ∘ₗ W.obj.ρ a ∘ₗ s
  have hu : ∀ a (x : V.obj.V × X.obj.V), e.symm (W.obj.ρ a (e x)) =
      (V.obj.ρ a x.1 + u a x.2, X.obj.ρ a x.2) := fun a x => by
    rw [he, map_add, map_add, hi, hei]
    refine Prod.ext rfl ?_
    rw [Prod.snd_add, zero_add, hep, ← hp, hps]
  have hn : ∀ n : ℕ, (n : ℂ) + 1 ≠ 0 := fun n => Nat.cast_add_one_ne_zero n
  let t (n : ℕ) : (V.obj.V × X.obj.V) ≃ₗ[ℂ] V.obj.V × X.obj.V :=
    (LinearEquiv.refl ℂ _).prodCongr (LinearEquiv.smulOfNeZero ℂ _ _ (hn n))
  have ht : ∀ n a (x : V.obj.V × X.obj.V), (e.symm ≪≫ₗ t n).conj (W.obj.ρ a) x =
      (V.obj.ρ a x.1, X.obj.ρ a x.2) + ((n : ℂ) + 1)⁻¹ • (u a x.2, 0) := fun n a x => by
    obtain ⟨y, rfl⟩ := (t n).surjective x
    have h1 : (e.symm ≪≫ₗ t n).conj (W.obj.ρ a) (t n y) = t n (e.symm (W.obj.ρ a (e y))) := by
      change t n (e.symm (W.obj.ρ a (e ((t n).symm (t n y))))) = _
      rw [(t n).symm_apply_apply]
    rw [h1, hu]
    refine Prod.ext ?_ ?_
    · change V.obj.ρ a y.1 + u a y.2 = V.obj.ρ a y.1 + ((n : ℂ) + 1)⁻¹ • u a (((n : ℂ) + 1) • y.2)
      rw [map_smul, inv_smul_smul₀ (hn n)]
    · change ((n : ℂ) + 1) • X.obj.ρ a y.2 = X.obj.ρ a (((n : ℂ) + 1) • y.2) + _ • (0 : X.obj.V)
      rw [map_smul, smul_zero, add_zero]
  have hlim : ∀ a, ConvergesTo (fun n => (e.symm ≪≫ₗ t n).conj (W.obj.ρ a))
      ((prod V X).obj.ρ a) := fun a x φ => by
    have h0 : Tendsto (fun n : ℕ => ((n : ℂ) + 1)⁻¹) atTop (𝓝 0) := by
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℂ)
    have h1 : ∀ n, φ ((e.symm ≪≫ₗ t n).conj (W.obj.ρ a) x) =
        φ ((prod V X).obj.ρ a x) + ((n : ℂ) + 1)⁻¹ * φ (u a x.2, 0) := fun n => by
      rw [ht, map_add, map_smul]
      rfl
    simp only [h1]
    have h2 := (h0.mul_const (φ (u a x.2, 0))).const_add (φ ((prod V X).obj.ρ a x))
    rw [zero_mul, add_zero] at h2
    exact h2
  exact ⟨{ equiv := fun n => e.symm ≪≫ₗ t n
           conj_H := fun n => LinearMap.ext fun x => (ht n H x).trans (by
            have h1 : u H x.2 = 0 := by
              change (e.symm (W.obj.ρ H (s x.2))).1 = 0
              rw [hsH, (e.symm_apply_eq.2 (by rw [he, map_zero, zero_add]) :
                e.symm (s (X.obj.ρ H x.2)) = (0, X.obj.ρ H x.2))]
            rw [h1]
            exact (congrArg _ (smul_zero _)).trans (add_zero _))
           tendsto_E := hlim E
           tendsto_F := hlim F }⟩

end Degeneration

end RefinedNotions.ColourDegeneration
