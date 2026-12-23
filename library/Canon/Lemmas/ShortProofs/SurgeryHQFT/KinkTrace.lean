/-
The value of the drawing of an unknot as one negative crossing on two strands.
-/
import Canon.Lemmas.TensorCat.GCrossed.TrivialComponent
import Canon.Lemmas.TensorCat.PivotalDim
import Canon.FieldTheoryResults.SurgeryHQFT.Presentation

/-!
# The value of a negative kink

The closure of one negative crossing on two strands of degree `1` evaluates to the trace of the
inverse self-braiding of the colour.  A presentation by this drawing has the value `D⁻² Δ₋`.

## Main results

* `FieldTheoryResults.SurgeryHQFT.value_negKink`: the value of such a presentation.
-/

open CategoryTheory MonoidalCategory TensorCat PivotalCategoryB DefectTQFT

universe w w' v' v u

noncomputable section

namespace FieldTheoryResults.SurgeryHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

/-- A negative crossing at the degrees `g` and `h`, both `1`, is the inverse braiding. -/
theorem kink_braiding_inv {g h : G} (hg : g = 1) (hh : h = 1) (I : C)
    (hX : S.grading.component g ((S.action.F 1).obj I))
    (hX₁ : S.grading.component 1 ((S.action.F 1).obj I)) :
    ((eqToHom (congrArg (fun m => (S.action.F m).obj I) (by rw [hg, hh, one_mul] : 1 = g * h)) ≫
        (S.action.γ g h).inv.app I) ▷ (S.action.F 1).obj I ≫
      (S.braiding g _ hX ((S.action.F h).obj I)).inv) ≫
        (S.action.F 1).obj I ◁ eqToHom (congrArg (fun m => (S.action.F m).obj I) hh) =
      (S.trivialBraiding _ hX₁ ((S.action.F 1).obj I)).inv := by
  subst hg hh
  have h : S.action.unitIso.inv.app ((S.action.F 1).obj I) =
      eqToHom (congrArg (fun m => (S.action.F m).obj I) (one_mul 1).symm) ≫
        (S.action.γ 1 1).inv.app I := by
    rw [← cancel_epi (S.action.unitIso.hom.app ((S.action.F 1).obj I)), Iso.hom_inv_id_app,
      S.action.unitIso_hom_app_F 1 I]
    simp
  simp [BraidedGCrossed.trivialBraiding, h]

variable [RightRigidCategory C] [PivotalCategoryB C]

/-- Isomorphic objects of degree `1` have the same trace of the inverse self-braiding. -/
theorem scalarTrace_trivialBraiding_inv_congr {A B : C} (hA : S.grading.component 1 A)
    (hB : S.grading.component 1 B) (e : A ≅ B) :
    scalarTrace k (S.trivialBraiding A hA A).inv = scalarTrace k (S.trivialBraiding B hB B).inv := by
  have h : (S.trivialBraiding A hA A).hom ≫ (e.hom ⊗ₘ e.hom) =
      (e.hom ⊗ₘ e.hom) ≫ (S.trivialBraiding B hB B).hom := by
    rw [MonoidalCategory.tensorHom_def,
      ← reassoc_of% BraidedGCrossed.trivialBraiding_naturality_right S A hA e.hom,
      ← BraidedGCrossed.trivialBraiding_naturality_left S hA hB, whisker_exchange_assoc,
      Category.assoc]
  have hi : (S.trivialBraiding B hB B).inv =
      (tensorIso e e).inv ≫ (S.trivialBraiding A hA A).inv ≫ (tensorIso e e).hom := by
    rw [Iso.eq_inv_comp, Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    exact h
  rw [hi, scalarTrace_comp_comm, Category.assoc, Iso.hom_inv_id, Category.comp_id]

omit [Preadditive C] [Linear k C] [RightRigidCategory C] [PivotalCategoryB C] in
/-- A morphism of two factors moved to the first two of three, the third the unit. -/
theorem kink_reassoc {A B : C} (M : A ⊗ A ⟶ A ⊗ B) (e : B = A) :
    ((α_ A A (𝟙_ C)).inv ≫ M ▷ 𝟙_ C ≫ (α_ A B (𝟙_ C)).hom) ≫
        (A ◁ eqToHom e ▷ 𝟙_ C) ≫ 𝟙 _ =
      (whiskerLeftIso A (ρ_ A).symm).inv ≫ (M ≫ A ◁ eqToHom e) ≫
        (whiskerLeftIso A (ρ_ A).symm).hom := by
  subst e
  simp

variable {ι : Type} (V : ι → C) (d : ι → G) (hV : ∀ c, S.grading.component (d c) (V c))

/-- One negative crossing of two strands of a colour of degree `1`, closed up, is the trace of
the inverse self-braiding of the colour. -/
theorem couponBraidTrace_negKink {m : ℕ} (inputs outputs : Fin m → List (G × ι))
    (shift : Fin m → G) (f : ∀ c, rowObj S V (inputs c) ⟶ rowObj S V (outputs c)) (c : ι)
    (hc : d c = 1) (hI : S.grading.component 1 (V c))
    (h : wordRow d ([(0, false)] : List (Fin (2 - 1) × Bool))
      (layerBottom outputs shift [.inr (1, c), .inr (1, c)]) =
        layerTop inputs shift [.inr (1, c), .inr (1, c)]) :
    couponBraidTrace S V inputs outputs shift f d hV ([(0, false)] : List (Fin (2 - 1) × Bool))
        [.inr (1, c), .inr (1, c)] h =
      scalarTrace k (S.trivialBraiding (V c) hI (V c)).inv := by
  let A := (S.action.F (1 : G)).obj (V c)
  have hA : S.grading.component 1 A := by
    simpa [strandDegree, hc] using S.map_component 1 (d c) _ (hV c)
  let J : A ⊗ A ≅ rowObj S V [((1 : G), c), (1, c)] := whiskerLeftIso A (ρ_ A).symm
  refine Eq.trans ?_ (scalarTrace_trivialBraiding_inv_congr hA hI (S.action.unitIso.app (V c)))
  have hlayer : layerHom S V inputs outputs shift f [.inr (1, c), .inr (1, c)] = 𝟙 _ := by
    have hid : ∀ {A B E : C} (e : A ≅ B ⊗ E), e.hom ≫ (𝟙 B ⊗ₘ 𝟙 E) ≫ e.inv = 𝟙 A :=
      fun e => by simp
    dsimp only [layerHom]
    refine Eq.trans ?_ (hid (rowAppendIso S V [(1, c)] [(1, c)]))
    exact congrArg (fun g => _ ≫ (𝟙 _ ⊗ₘ g) ≫ _) (hid (rowAppendIso S V [(1, c)] []))
  have hcast : ∀ (h' : G) (hh : h' = 1)
      (hl : [((1 : G), c), (h', c)] = [((1 : G), c), (1, c)]),
      eqToHom (congrArg (rowObj S V) hl) =
        A ◁ eqToHom (congrArg (fun m => (S.action.F m).obj (V c)) hh) ▷ 𝟙_ C := by
    rintro h' rfl hl
    simp
    rfl
  have hg : strandDegree d ((1 : G), c) = 1 := by simp [strandDegree, hc]
  have hh : (strandDegree d ((1 : G), c))⁻¹ * 1 = 1 := by simp [hg]
  unfold couponBraidTrace
  rw [← kink_braiding_inv hg hh (V c) (S.map_component 1 (d c) _ (hV c)) hA]
  change scalarTrace k ((𝟙 (rowObj S V [((1 : G), c), (1, c)]) ≫
    crossHom S d V hV 0 false [(1, c), (1, c)]) ≫ eqToHom (congrArg (rowObj S V) h) ≫
      layerHom S V inputs outputs shift f [.inr (1, c), .inr (1, c)]) = _
  rw [hlayer, crossHom]
  have hJ : ∀ M : A ⊗ A ⟶ A ⊗ A, scalarTrace k (J.inv ≫ M ≫ J.hom) = scalarTrace k M := fun M => by
    rw [scalarTrace_comp_comm, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  refine Eq.trans (congrArg (scalarTrace k) ?_) (hJ _)
  rw [Category.id_comp]
  exact (congrArg (fun e => _ ≫ e ≫ _) (hcast _ hh h)).trans (kink_reassoc _ _)

/-- **The value of a negative kink.**  A presentation by one negative crossing on two strands, one
component of degree `1` and no graph on them has the value `D⁻² Δ₋`. -/
theorem value_negKink {P : Filling S φ} (Q : SurgeryPresentation P) (D : k) (N : G → ℕ)
    (R : ∀ a, Fin (N a) → C) (hR : ∀ a i, S.grading.component a (R a i))
    (hn : Q.slots = 2) (hm : Q.components = 1)
    (hw : Q.word.map (fun a => ((a.1 : ℕ), a.2)) = [(0, false)])
    (c : Fin Q.components) (hd : Q.linkDegree c = 1)
    (hs : Q.segments = [.inr (1, .inr c), .inr (1, .inr c)]) :
    Q.value D N R hR = D ^ (-2 : ℤ) * neutralGaussSum S (R 1) (hR 1) false := by
  obtain ⟨n, m, w, segs, _, shift, deg, _, he, _, _, _, _, _, _, _⟩ := Q
  dsimp only at *
  subst hn hm
  obtain rfl : w = [(0, false)] := by
    refine List.map_injective_iff.2 ?_ (hw.trans rfl)
    exact fun a b hab => Prod.ext (Fin.ext (congrArg Prod.fst hab)) (congrArg Prod.snd hab :)
  change Fin 1 at c
  obtain rfl : c = 0 := Subsingleton.elim _ _
  subst hs
  obtain rfl : deg = fun _ => 1 := funext fun i => (congrArg deg (Subsingleton.elim i 0)).trans hd
  unfold SurgeryPresentation.value neutralGaussSum
  refine congrArg₂ (· * ·) (by norm_num) ?_
  refine Fintype.sum_equiv (Equiv.piUnique _) _ _ fun l => ?_
  refine congrArg₂ (· * ·) (Fintype.prod_unique _) ?_
  exact couponBraidTrace_negKink _ _ _ _ _ _ _ (Sum.inr 0) rfl (hR 1 _) _

end FieldTheoryResults.SurgeryHQFT

end
