import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldKohno.Complex.Assembly
import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldKohno.Complex.Model
import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldKohno.Complex.SectorColouring
import Canon.Other.Proofs.Lemmas.QuantumGroup.Exchange.SummandEmbedding

/-!
# The colouring of a coloured sum at parameter one

The units of the colours with themselves colour a coloured sum of simples at parameter one as a
module of Serre's Lie algebra. A sum of simples whose highest weights occur among the colours is a
coloured summand of it, with the same sectors in the tensor powers.

## Main results

* `Canon.WeightRepresentation.exists_isColouring_colourSum`
* `Canon.WeightRepresentation.exists_isColouredSummand_colourSum`
* `Canon.WeightRepresentation.Summands.labelledSpan_eq_colourSector`
-/

noncomputable section

open CategoryTheory
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Canon.WeightRepresentation

open SerreAlgebra FiniteType FiniteType.KZ QuantumGroup RootDatum.TriangularModel

variable {I : Type} [DecidableEq I] {D : CartanDatum I}
  {Q : (I → ℤ) → WeightRepresentation D.weightLattice (1 : ℂˣ)} {R : Type} [Fintype R]
  [DecidableEq R] {w : Option R → I → ℤ}

omit [DecidableEq I] in
/-- A subspace of a simple that contains the highest weight vector and is stable under the `F i`
is everything. -/
theorem IsHighest.eq_top_of_stable {L : WeightRepresentation D.weightLattice (1 : ℂˣ)} {l : I → ℤ}
    {v : L.space} {φ : L.space →ₗ[ℂ] ℂ} (h : IsHighest L l v φ) {N : Submodule ℂ L.space}
    (hv : v ∈ N) (hF : ∀ i, ∀ x ∈ N, L.F i x ∈ N) : N = ⊤ := by
  refine eq_top_iff.2 fun z _ => ?_
  obtain ⟨y, rfl⟩ := h.generated z
  suffices ∀ y, ∀ x ∈ N, L.lower y x ∈ N from this y v hv
  intro y
  induction y using Pos.induction with
  | algebraMap r => exact fun x hx => by simpa [Module.algebraMap_end_apply] using N.smul_mem r hx
  | theta i => exact fun x hx => by rw [lower_theta]; exact hF i x hx
  | mul a b ha hb =>
    intro x hx
    rw [map_mul, Module.End.mul_apply]
    exact ha _ (hb x hx)
  | add a b ha hb =>
    intro x hx
    rw [map_add, LinearMap.add_apply]
    exact add_mem (ha x hx) (hb x hx)

variable [Fintype I]

/-- The units of the colours with themselves, highest vectors and their coefficients colour a
coloured sum of simples. -/
theorem exists_isColouring_colourSum (hD : D.IsFiniteType) {t : D.lieAlgebra ℂ ⊗[ℂ] D.lieAlgebra ℂ}
    (ht : IsStandardCasimir D t) (hQ : ∀ c, ∃ v φ, IsHighest (Q (w c)) (w c) v φ) :
    letI U := piRep fun c => Q (w c)
    letI := LieRingModule.compLieHom U.space (serreAction U)
    letI : LieModule ℂ (D.lieAlgebra ℂ) U.space := LieModule.compLieHom U.space (serreAction U)
    ∃ (top : Option R → U.space) (coef : Option R → Module.Dual ℂ U.space),
      IsColouring D t (fun c => (colourUnit Q w ⟨(c, c), rfl⟩).toLinearMap) w top ∧
      (∀ c, coef c (top c) = 1) ∧
      ∀ c i y, coef c ⁅genH ℂ (Matrix.of D.a) i, y⁆ = (w c i : ℂ) * coef c y := by
  let U := piRep fun c => Q (w c)
  let := LieRingModule.compLieHom U.space (serreAction U)
  let : LieModule ℂ (D.lieAlgebra ℂ) U.space := LieModule.compLieHom U.space (serreAction U)
  choose v φ h using hQ
  let i₀ := fun c => piIncl (fun c => Q (w c)) c
  let p₀ := fun c => piProj (fun c => Q (w c)) c
  have hπ : ∀ c (y : U.space), (colourUnit Q w ⟨(c, c), rfl⟩).toLinearMap y =
      (i₀ c).toLinearMap ((p₀ c).toLinearMap y) := fun c y => by
    rw [colourUnit_self]; rfl
  refine ⟨fun c => (i₀ c).toLinearMap (v c), fun c => φ c ∘ₗ (p₀ c).toLinearMap,
    ⟨fun c x y => map_serreAction _ x y, ?_, fun c c' hne => ?_, fun c => ?_, fun c i => ?_,
      fun c i => ?_, fun c => ?_⟩, fun c => ?_, fun c i y => ?_⟩
  · refine LinearMap.ext fun y => ?_
    rw [LinearMap.sum_apply, Finset.sum_congr rfl fun c _ => hπ c y]
    exact piSummands_sum _ w (fun c => ⟨v c, φ c, h c⟩) y
  · refine LinearMap.ext fun y => ?_
    rw [Module.End.mul_apply, hπ, hπ, LinearMap.zero_apply,
      show (p₀ c).toLinearMap ((i₀ c').toLinearMap ((p₀ c').toLinearMap y)) = 0 from
        Pi.single_eq_of_ne (M := fun c => (Q (w c)).space) hne _, map_zero]
  · let X : (Q (w c)).space →ₗ[ℂ] U.space :=
      actProduct (serreAction U) t ∘ₗ (i₀ c).toLinearMap -
        (D.casimirValue (w c) : ℂ) • (i₀ c).toLinearMap
    have hcomm : ∀ z (x : (Q (w c)).space),
        X (serreAction (Q (w c)) z x) = serreAction U z (X x) := fun z x => by
      simp only [X, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply,
        map_serreAction, map_sub, map_smul]
      rw [← Module.End.mul_apply, ← (commute_actProduct_standardCasimir hD ht _ z).eq,
        Module.End.mul_apply]
      exact congrArg (fun y => _ - (D.casimirValue (w c) : ℂ) • y) (map_serreAction (i₀ c) z x)
    have hX : LinearMap.ker X = ⊤ := (h c).eq_top_of_stable (by
      rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
      refine (standardCasimir_spec hD ht).2.2 U.space (serreAction U) _ _ (fun i => ?_) fun i => ?_
      · rw [(serreAction_gen U i).1, U.weightScalar_apply _ ((i₀ c).map_mem _ _ (h c).mem)]
      · rw [(serreAction_gen U i).2.1, ← (i₀ c).comm_E, (h c).E_eq_zero, map_zero])
      fun i x hx => by
        rw [LinearMap.mem_ker] at hx ⊢
        rw [← (serreAction_gen (Q (w c)) i).2.2, hcomm, hx, map_zero]
    refine LinearMap.ext fun y => ?_
    have e : X ((p₀ c).toLinearMap y) = 0 := LinearMap.mem_ker.1 (hX ▸ Submodule.mem_top)
    rw [LinearMap.sub_apply, sub_eq_zero] at e
    rw [Module.End.mul_apply, LinearMap.smul_apply, hπ]
    exact e
  · change serreAction U _ _ = _
    rw [(serreAction_gen U i).1, U.weightScalar_apply _ ((i₀ c).map_mem _ _ (h c).mem)]
  · change serreAction U _ _ = _
    rw [(serreAction_gen U i).2.1, ← (i₀ c).comm_E, (h c).E_eq_zero, map_zero]
  · rw [hπ]
    exact congrArg (i₀ c).toLinearMap (Pi.single_eq_same (M := fun c => (Q (w c)).space) c (v c))
  · exact (congrArg (φ c) (Pi.single_eq_same (M := fun c => (Q (w c)).space) c (v c))).trans
      (h c).apply_self
  · change φ c ((p₀ c).toLinearMap (serreAction U _ y)) = (w c i : ℂ) * φ c _
    rw [map_serreAction, (serreAction_gen _ i).1]
    refine LinearMap.congr_fun (f := φ c ∘ₗ (Q (w c)).weightScalar fun μ => (μ i : ℂ))
      (g := (w c i : ℂ) • φ c) ((Q (w c)).ext_weight fun μ x hx => ?_) _
    rw [LinearMap.comp_apply, (Q (w c)).weightScalar_apply _ hx, map_smul, LinearMap.smul_apply,
      smul_eq_mul, smul_eq_mul]
    rcases eq_or_ne μ (w c) with rfl | hne
    · rfl
    · rw [(h c).apply_of_ne μ hne x hx, mul_zero, mul_zero]

variable {V : Type} [AddCommGroup V] [Module ℂ V] [LieRingModule (D.lieAlgebra ℂ) V]
  [LieModule ℂ (D.lieAlgebra ℂ) V] [FiniteDimensional ℂ V]

omit [Fintype I] in
/-- A sum of simples whose weights are those of some of the colours is a coloured summand. -/
theorem exists_isColouredSummand_colourSum (hD : D.IsFiniteType)
    (hQ : ∀ c, ∃ v φ, IsHighest (Q (w c)) (w c) v φ) {ιV : Type} [Fintype ιV]
    (S : Summands (ofLieModule V hD) ιV)
    (hS : (∀ r s, r ≠ s → ∀ x, (S.proj r).toLinearMap ((S.incl s).toLinearMap x) = 0) ∧
      ∀ z, ∑ r, (S.incl r).toLinearMap ((S.proj r).toLinearMap z) = z)
    {emb : ιV → R} (hemb : Function.Injective emb) (hwt : ∀ i, w (some (emb i)) = S.wt i) :
    letI U := piRep fun c => Q (w c)
    letI := LieRingModule.compLieHom U.space (serreAction U)
    letI : LieModule ℂ (D.lieAlgebra ℂ) U.space := LieModule.compLieHom U.space (serreAction U)
    ∃ (j : V →ₗ[ℂ] U.space) (f : U.space →ₗ[ℂ] V) (piV : R → Module.End ℂ V),
      IsColouredSummand D (fun c => (colourUnit Q w ⟨(c, c), rfl⟩).toLinearMap) j piV
        (Set.range emb) ∧
      (∀ (x : D.lieAlgebra ℂ) y, f ⁅x, y⁆ = ⁅x, f y⁆) ∧ (∀ v, f (j v) = v) ∧
      ∀ i μ, LinearMap.range (piV (emb i)) ⊓ lieWeightSpace (D := D) V μ =
        ((S.rep i).weightSpace μ).map (S.incl i).toLinearMap := by
  classical
  let U := piRep fun c => Q (w c)
  let := LieRingModule.compLieHom U.space (serreAction U)
  let : LieModule ℂ (D.lieAlgebra ℂ) U.space := LieModule.compLieHom U.space (serreAction U)
  let T := piSummands (fun c => Q (w c)) w hQ
  obtain ⟨j, p, hjp, -, hjwt⟩ := S.exists_embedding T hS.2 hS.1
    (fun r s h x => piSummands_proj_incl_of_ne _ w hQ h x) (fun i => some (emb i))
    ((Option.some_injective _).comp hemb) hwt
  have hπ : ∀ c (y : U.space), (colourUnit Q w ⟨(c, c), rfl⟩).toLinearMap y =
      (T.incl c).toLinearMap ((T.proj c).toLinearMap y) := fun c y => by
    rw [colourUnit_self]; rfl
  have hmem : ∀ i x, j.toLinearMap ((S.incl i).toLinearMap x) ∈
      LinearMap.range (T.incl (some (emb i))).toLinearMap := fun i x => by
    have hle : (⊤ : Submodule ℂ (S.rep i).space) ≤ (LinearMap.range
        (T.incl (some (emb i))).toLinearMap).comap (j.toLinearMap ∘ₗ (S.incl i).toLinearMap) := by
      rw [← (S.rep i).iSup_weightSpace]
      exact iSup_le fun μ => Submodule.map_le_iff_le_comap.1
        ((hjwt i μ).le.trans LinearMap.map_le_range)
    exact hle Submodule.mem_top
  let piV : R → Module.End ℂ V :=
    Function.extend emb (fun i => (S.proj i ≫ S.incl i).toLinearMap) 0
  have hpiV : ∀ i (v : V), piV (emb i) v = (S.incl i).toLinearMap ((S.proj i).toLinearMap v) :=
    fun i v => congrArg (fun f : Module.End ℂ V => f v) (hemb.extend_apply _ _ i)
  refine ⟨j.toLinearMap, p.toLinearMap, piV, ⟨fun x v => ?_, ?_, ?_, fun v => ?_⟩,
    fun x y => ?_, fun v => LinearMap.congr_fun (congrArg Hom.toLinearMap hjp) v,
    fun i μ => ?_⟩
  · exact (congrArg j.toLinearMap
      (LinearMap.congr_fun (LieHom.congr_fun (serreAction_ofLieModule hD) x) v).symm).trans
      (map_serreAction j x v)
  · exact Function.LeftInverse.injective (g := p.toLinearMap) fun v =>
      LinearMap.congr_fun (congrArg Hom.toLinearMap hjp) v
  · rintro _ ⟨i, rfl⟩ v
    rw [hπ, hpiV]
    have hs : ∀ s x, (T.incl (some (emb i))).toLinearMap ((T.proj (some (emb i))).toLinearMap
        (j.toLinearMap ((S.incl s).toLinearMap x))) =
          if s = i then j.toLinearMap ((S.incl s).toLinearMap x) else 0 := fun s x => by
      obtain ⟨y, hy⟩ := hmem s x
      rw [← hy]
      split_ifs with hsi
      · subst hsi; rw [T.proj_incl]
      · rw [show (T.proj _).toLinearMap ((T.incl _).toLinearMap y) = 0 from
          piSummands_proj_incl_of_ne _ w hQ
            (fun e => hsi (hemb (Option.some_injective _ e)).symm) y, map_zero]
    suffices ∀ z : (ofLieModule V hD).space,
        (T.incl (some (emb i))).toLinearMap
            ((T.proj (some (emb i))).toLinearMap (j.toLinearMap z)) =
          j.toLinearMap ((S.incl i).toLinearMap ((S.proj i).toLinearMap z)) from this v
    intro z
    conv_lhs => rw [← hS.2 z]
    simp only [map_sum, hs]
    rw [Finset.sum_ite_eq' Finset.univ i, if_pos (Finset.mem_univ _)]
  · refine (Finset.sum_congr (s₂ := Finset.univ.image emb)
      (Finset.ext fun r => by simp) fun _ _ => rfl).trans ?_
    rw [Finset.sum_image fun a _ b _ e => hemb e]
    exact (Finset.sum_congr rfl fun i _ => hpiV i v).trans (hS.2 v)
  · exact (map_serreAction p x y).trans
      (LinearMap.congr_fun (LieHom.congr_fun (serreAction_ofLieModule hD) x) _)
  · refine le_antisymm ?_ ?_
    · rintro x ⟨⟨y, rfl⟩, hμ⟩
      refine ⟨_, (S.proj i).map_mem μ _ hμ, ?_⟩
      rw [hpiV]
      exact congrArg _ (S.proj_incl i _)
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨⟨(S.incl i).toLinearMap x, (hpiV i _).trans (congrArg _ (S.proj_incl i x))⟩,
        (S.incl i).map_mem μ x hx⟩

omit [Fintype I] [DecidableEq R] [Fintype R] in
/-- The part of a tensor power given by the colours of a coloured summand is its sector. -/
theorem Summands.labelledSpan_eq_colourSector {ιV : Type} {hD : D.IsFiniteType}
    (S : Summands (ofLieModule V hD) ιV) {emb : ιV → R} {piV : R → Module.End ℂ V}
    (hpiV : ∀ i μ, LinearMap.range (piV (emb i)) ⊓ lieWeightSpace (D := D) V μ =
      ((S.rep i).weightSpace μ).map (S.incl i).toLinearMap)
    (hwt : ∀ i, w (some (emb i)) = S.wt i) {n : ℕ} (col : Fin n → I → ℤ) (μ : I → ℤ) :
    labelledSpan
        (fun a : R × (I → ℤ) => LinearMap.range (piV a.1) ⊓ lieWeightSpace (D := D) V a.2)
        (fun a : Fin n → R × (I → ℤ) => ((∀ j, (a j).1 ∈ Set.range emb) ∧
          ((List.ofFn fun j => (a j).1).map fun r => w (some r)).Perm (List.ofFn col)) ∧
          ∑ j, (a j).2 = μ) =
      S.colourSector col μ := by
  have key := map_labelledSpan (K := ℂ) (LinearMap.id : V →ₗ[ℂ] V) (Prod.map emb id)
    (Q := fun a : ιV × (I → ℤ) => ((S.rep a.1).weightSpace a.2).map (S.incl a.1).toLinearMap)
    (Q' := fun a : R × (I → ℤ) => LinearMap.range (piV a.1) ⊓ lieWeightSpace (D := D) V a.2)
    (fun a => (hpiV a.1 a.2).trans (Submodule.map_id _).symm) (n := n)
    (P := fun a : Fin n → ιV × (I → ℤ) =>
      ((List.ofFn fun j => (a j).1).map S.wt).Perm (List.ofFn col) ∧ ∑ j, (a j).2 = μ)
    (P' := fun a : Fin n → R × (I → ℤ) => ((∀ j, (a j).1 ∈ Set.range emb) ∧
      ((List.ofFn fun j => (a j).1).map fun r => w (some r)).Perm (List.ofFn col)) ∧
      ∑ j, (a j).2 = μ) fun a => ?_
  · rw [← key, PiTensorProduct.map_id, Submodule.map_id]
    rfl
  · simp only [List.map_ofFn, Function.comp_def]
    constructor
    · rintro ⟨⟨hr, hc⟩, hμ⟩
      choose r hr using hr
      refine ⟨fun j => (r j, (a j).2), ⟨?_, hμ⟩, funext fun j => Prod.ext (hr j) rfl⟩
      simpa only [← hwt, hr] using hc
    · rintro ⟨r, ⟨hc, hμ⟩, rfl⟩
      exact ⟨⟨fun j => ⟨_, rfl⟩, by simpa [hwt] using hc⟩, by simpa using hμ⟩

end Canon.WeightRepresentation

end
