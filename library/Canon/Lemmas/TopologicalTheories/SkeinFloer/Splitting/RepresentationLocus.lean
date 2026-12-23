/-
Representations of a split three-manifold as the common tuples of the two sides.
-/
import Canon.Lemmas.CharacterVariety.TraceCoordinatePoints
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Splitting.SurfaceGenerates
import Canon.Lemmas.FloerAnalysis.BDC.SplittingGlue
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.Topology.Algebra.Group.Matrix

/-!
# The representation space of a Heegaard splitting

Let `s` be a family generating the group of the Heegaard surface, and let the groups of the two
pieces be free.  A tuple of matrices indexed by `s` comes from a representation of the group of
the space exactly when it comes from both pieces, by the theorem of van Kampen, and then from
only one, as the surface generates.  The tuples from one piece form a closed embedded copy of
the power of `SL₂(ℂ)`, so the space of representations is homeomorphic to the closed intersection
of the two copies.

## Main results

* `FarTopology.SkeinFloer.Splitting.continuous_freeGroup_lift`: words are continuous.
* `FarTopology.SkeinFloer.Splitting.isClosedEmbedding_pullback`: the tuples of one piece.
* `FarTopology.SkeinFloer.Splitting.range_surfaceValues_eq`: representations are common tuples.
* `FarTopology.SkeinFloer.Splitting.isEmbedding_surfaceValues`,
  `FarTopology.SkeinFloer.Splitting.exists_homeomorph_commonTuples`: the homeomorphism.
-/

open Set Topology Manifold3 CharacterVariety
open scoped MatrixGroups

noncomputable section

namespace FarTopology.SkeinFloer.Splitting

section Words

variable {A : Type*} [Group A] [TopologicalSpace A] [IsTopologicalGroup A] {κ : Type*}

/-- The value of a word depends continuously on the values of the letters. -/
theorem continuous_freeGroup_lift (w : FreeGroup κ) :
    Continuous fun x : κ → A => FreeGroup.lift x w := by
  induction w using FreeGroup.induction_on with
  | C1 => simpa using continuous_const
  | of i => simpa using continuous_apply i
  | inv_of i hi => exact (continuous_inv.comp hi).congr fun x => (map_inv _ _).symm
  | mul a b ha hb =>
    exact (continuous_mul.comp (ha.prodMk hb)).congr fun x => (map_mul _ _ _).symm

/-- Pulling tuples back along a family which generates a free group is a closed embedding. -/
theorem isClosedEmbedding_pullback [T2Space A] {ι : Type*} (v : ι → FreeGroup κ)
    (hv : Subgroup.closure (range v) = ⊤) :
    IsClosedEmbedding fun (x : κ → A) (j : ι) => FreeGroup.lift x (v j) := by
  have hs : Function.Surjective (FreeGroup.lift v) := by
    rw [← MonoidHom.range_eq_top, FreeGroup.range_lift_eq_closure]
    exact hv
  choose r hr using fun k => hs (FreeGroup.of k)
  refine Function.LeftInverse.isClosedEmbedding (f := fun (z : ι → A) k => FreeGroup.lift z (r k))
    (fun x => funext fun k => ?_) (continuous_pi fun k => continuous_freeGroup_lift _)
    (continuous_pi fun j => continuous_freeGroup_lift _)
  have e : (FreeGroup.lift fun j => FreeGroup.lift x (v j)) =
      (FreeGroup.lift x).comp (FreeGroup.lift v) := FreeGroup.ext_hom _ _ fun j => by simp
  dsimp only
  rw [e, MonoidHom.comp_apply, hr, FreeGroup.lift_apply_of]

end Words

variable {M : Type*} [TopologicalSpace M] [T2Space M] {g : ℕ} {H₁ H₂ : Set M}

/-- The inclusion of the Heegaard surface in the first piece, on fundamental groups. -/
abbrev surfaceToFst (H₁ H₂ : Set M) (x : ↥(H₁ ∩ H₂)) :
    FundamentalGroup ↥(H₁ ∩ H₂) x →* FundamentalGroup ↥H₁ ⟨x.1, x.2.1⟩ :=
  FundamentalGroup.map (ContinuousMap.inclusion inter_subset_left : C(↥(H₁ ∩ H₂), ↥H₁)) x

/-- The inclusion of the Heegaard surface in the second piece, on fundamental groups. -/
abbrev surfaceToSnd (H₁ H₂ : Set M) (x : ↥(H₁ ∩ H₂)) :
    FundamentalGroup ↥(H₁ ∩ H₂) x →* FundamentalGroup ↥H₂ ⟨x.1, x.2.2⟩ :=
  FundamentalGroup.map (ContinuousMap.inclusion inter_subset_right : C(↥(H₁ ∩ H₂), ↥H₂)) x

/-- The inclusion of the Heegaard surface in the space, on fundamental groups. -/
abbrev surfaceToSpace (H₁ H₂ : Set M) (x : ↥(H₁ ∩ H₂)) :
    FundamentalGroup ↥(H₁ ∩ H₂) x →* FundamentalGroup M x.1 :=
  FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(H₁ ∩ H₂), M)) x

omit [T2Space M] in
/-- The inclusion of the surface factors through the first piece. -/
theorem map_surfaceToFst (x : ↥(H₁ ∩ H₂)) (c : FundamentalGroup ↥(H₁ ∩ H₂) x) :
    FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(↥H₁, M)) ⟨x.1, x.2.1⟩
      (surfaceToFst H₁ H₂ x c) = surfaceToSpace H₁ H₂ x c := by
  obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective c
  rfl

omit [T2Space M] in
/-- The inclusion of the surface factors through the second piece. -/
theorem map_surfaceToSnd (x : ↥(H₁ ∩ H₂)) (c : FundamentalGroup ↥(H₁ ∩ H₂) x) :
    FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(↥H₂, M)) ⟨x.1, x.2.2⟩
      (surfaceToSnd H₁ H₂ x c) = surfaceToSpace H₁ H₂ x c := by
  obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective c
  rfl

variable (h : IsHeegaardSplitting g H₁ H₂) {x : ↥(H₁ ∩ H₂)} {ι : Type*}
  {s : ι → FundamentalGroup ↥(H₁ ∩ H₂) x} (hs : Subgroup.closure (range s) = ⊤)

include h hs

/-- The images of generators of the surface generate the group of the space. -/
theorem closure_range_surfaceToSpace :
    Subgroup.closure (range fun j => surfaceToSpace H₁ H₂ x (s j)) = ⊤ := by
  rw [show (fun j => surfaceToSpace H₁ H₂ x (s j)) = surfaceToSpace H₁ H₂ x ∘ s from rfl,
    range_comp, ← MonoidHom.map_closure, hs, ← MonoidHom.range_eq_map, MonoidHom.range_eq_top]
  exact surjective_map_surface h x

/-- The generators of the surface, pushed into the first piece, generate its group, read in any
free basis. -/
theorem closure_range_fst {κ : Type*}
    (fst : FundamentalGroup ↥H₁ ⟨x.1, x.2.1⟩ ≃* FreeGroup κ) :
    Subgroup.closure (range fun j => fst (surfaceToFst H₁ H₂ x (s j))) = ⊤ := by
  rw [show (fun j => fst (surfaceToFst H₁ H₂ x (s j))) =
      (fst.toMonoidHom.comp (surfaceToFst H₁ H₂ x)) ∘ s from rfl,
    range_comp, ← MonoidHom.map_closure, hs, ← MonoidHom.range_eq_map, MonoidHom.range_eq_top]
  exact fst.surjective.comp (surjective_map_surface_fst h x)

/-- The generators of the surface, pushed into the second piece, generate its group, read in any
free basis. -/
theorem closure_range_snd {κ : Type*}
    (snd : FundamentalGroup ↥H₂ ⟨x.1, x.2.2⟩ ≃* FreeGroup κ) :
    Subgroup.closure (range fun j => snd (surfaceToSnd H₁ H₂ x (s j))) = ⊤ := by
  rw [show (fun j => snd (surfaceToSnd H₁ H₂ x (s j))) =
      (snd.toMonoidHom.comp (surfaceToSnd H₁ H₂ x)) ∘ s from rfl,
    range_comp, ← MonoidHom.map_closure, hs, ← MonoidHom.range_eq_map, MonoidHom.range_eq_top]
  exact snd.surjective.comp (surjective_map_surface_snd h x)

/-- **Representations of the space are the tuples common to the two sides.**  A tuple indexed by
generators of the surface is the tuple of values of a homomorphism of the group of the space
exactly when it comes from homomorphisms of the free groups of both pieces. -/
theorem range_surfaceValues_eq {A : Type*} [Group A] {κ₁ κ₂ : Type*}
    (fst : FundamentalGroup ↥H₁ ⟨x.1, x.2.1⟩ ≃* FreeGroup κ₁)
    (snd : FundamentalGroup ↥H₂ ⟨x.1, x.2.2⟩ ≃* FreeGroup κ₂) :
    (range fun (ρ : FundamentalGroup M x.1 →* A) (j : ι) => ρ (surfaceToSpace H₁ H₂ x (s j))) =
      (range fun (y : κ₁ → A) (j : ι) => FreeGroup.lift y (fst (surfaceToFst H₁ H₂ x (s j)))) ∩
        range fun (y : κ₂ → A) (j : ι) => FreeGroup.lift y (snd (surfaceToSnd H₁ H₂ x (s j))) := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨ρ, rfl⟩
    let f₁ : FreeGroup κ₁ →* A := (ρ.comp (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(↥H₁, M)) ⟨x.1, x.2.1⟩)).comp fst.symm.toMonoidHom
    let f₂ : FreeGroup κ₂ →* A := (ρ.comp (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(↥H₂, M)) ⟨x.1, x.2.2⟩)).comp snd.symm.toMonoidHom
    refine ⟨⟨f₁ ∘ FreeGroup.of, funext fun j => ?_⟩, ⟨f₂ ∘ FreeGroup.of, funext fun j => ?_⟩⟩
    · dsimp only
      rw [show FreeGroup.lift (f₁ ∘ FreeGroup.of) = f₁ from FreeGroup.lift.apply_symm_apply f₁]
      simp only [f₁, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply]
      exact congrArg ρ (map_surfaceToFst x (s j))
    · dsimp only
      rw [show FreeGroup.lift (f₂ ∘ FreeGroup.of) = f₂ from FreeGroup.lift.apply_symm_apply f₂]
      simp only [f₂, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply]
      exact congrArg ρ (map_surfaceToSnd x (s j))
  · rintro z ⟨⟨y₁, rfl⟩, y₂, hy⟩
    let f₁ := (FreeGroup.lift y₁).comp fst.toMonoidHom
    let f₂ := (FreeGroup.lift y₂).comp snd.toMonoidHom
    have hf : f₁.comp (surfaceToFst H₁ H₂ x) = f₂.comp (surfaceToSnd H₁ H₂ x) :=
      MonoidHom.eq_of_eqOn_dense hs (by rintro _ ⟨j, rfl⟩; exact (congrFun hy j).symm)
    obtain ⟨ρ, hρ, -⟩ := FloerAnalysis.BDC.exists_monoidHom_of_agree h x.2 f₁ f₂ hf
    refine ⟨ρ, funext fun j => ?_⟩
    dsimp only
    rw [← map_surfaceToFst x (s j)]
    exact DFunLike.congr_fun hρ _

/-- The values on the generators of the surface embed the space of representations. -/
theorem isEmbedding_surfaceValues :
    @IsEmbedding _ _ (repTopology (FundamentalGroup M x.1)) inferInstance
      fun (ρ : FundamentalGroup M x.1 →* SL(2, ℂ)) (j : ι) => ρ (surfaceToSpace H₁ H₂ x (s j)) := by
  have hgen := closure_range_surfaceToSpace h hs
  let _ := repTopology (FundamentalGroup M x.1)
  refine ⟨⟨?_⟩, fun ρ τ hρτ => MonoidHom.eq_of_eqOn_dense hgen ?_⟩
  · rw [repTopology_eq_induced_of_closure _ hgen]
    have hv : IsInducing fun (z : ι → SL(2, ℂ)) (j : ι) => (z j).1 :=
      IsInducing.piMap fun _ => IsInducing.subtypeVal
    rw [hv.eq_induced, induced_compose]
    rfl
  · rintro _ ⟨j, rfl⟩
    exact congrFun hρτ j

/-- The space of representations of the group of the space is homeomorphic to the closed set of
tuples common to the two sides, by the values on the generators of the surface. -/
theorem exists_homeomorph_commonTuples {κ₁ κ₂ : Type*}
    (fst : FundamentalGroup ↥H₁ ⟨x.1, x.2.1⟩ ≃* FreeGroup κ₁)
    (snd : FundamentalGroup ↥H₂ ⟨x.1, x.2.2⟩ ≃* FreeGroup κ₂) :
    let C : Set (ι → SL(2, ℂ)) :=
      (range fun (y : κ₁ → SL(2, ℂ)) j => FreeGroup.lift y (fst (surfaceToFst H₁ H₂ x (s j)))) ∩
        range fun (y : κ₂ → SL(2, ℂ)) j => FreeGroup.lift y (snd (surfaceToSnd H₁ H₂ x (s j)))
    IsClosed C ∧ ∃ e : @Homeomorph (FundamentalGroup M x.1 →* SL(2, ℂ)) C
      (repTopology (FundamentalGroup M x.1)) inferInstance,
      ∀ ρ j, (e ρ : ι → SL(2, ℂ)) j = ρ (surfaceToSpace H₁ H₂ x (s j)) := by
  intro C
  let _ := repTopology (FundamentalGroup M x.1)
  refine ⟨(isClosedEmbedding_pullback _ (closure_range_fst h hs fst)).isClosed_range.inter
    (isClosedEmbedding_pullback _ (closure_range_snd h hs snd)).isClosed_range, ?_⟩
  exact ⟨(isEmbedding_surfaceValues h hs).toHomeomorph.trans
    (Homeomorph.setCongr (range_surfaceValues_eq h hs fst snd)), fun _ _ => rfl⟩

end FarTopology.SkeinFloer.Splitting
