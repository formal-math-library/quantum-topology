import Canon.Lemmas.MainEquivalence.CompactValues.Telescope
import Canon.Lemmas.MainEquivalence.TStructure.ReadDegrees

/-!
# Towers of truncations

Let `τ m` be t-structures whose objects of degrees at least `n` do not depend on `n`, so that
truncation splits off the part of an object that such objects do not see; and let these objects
become fewer as `m` grows.  Crystals on a union of open parts are an example: at the step `m` the
crystals that vanish on the part `m` are split off.  If every functor on which a t-structure is read
vanishes on what is split off from some step on, then every object is the telescope of its
truncations, and a compact object is one of them.

## Main results

* `SatakeTheory.MainEquivalence.exists_truncLE_step`: the map from a truncation to the next one, and
  its cone.
* `SatakeTheory.MainEquivalence.exists_telescope_truncLE_of_tower`: the telescope of the truncations.
* `SatakeTheory.MainEquivalence.exists_le_of_factorsFiniteSums`: compact objects.
-/

universe w v

open CategoryTheory Limits Pretriangulated Triangulated Triangulated.CompactThick

namespace SatakeTheory.MainEquivalence

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- **An object is the telescope** of a sequence that maps to it, if functors on which a t-structure
is read are eventually bijective on these maps. -/
theorem IsReadOn.exists_telescope_of_isIso [HasCoproducts.{w} C] {t : TStructure C} {ι : Type*}
    {H : ι → C ⥤ AddCommGrpCat.{v}} (h : IsReadOn t H) [∀ i, (H i).IsHomological]
    [∀ i, PreservesColimitsOfShape (Discrete (ULift.{w} ℕ)) (H i)] {W : ℕ → C}
    {s : ∀ n, W n ⟶ W (n + 1)} {X : C} {p : ∀ n, W n ⟶ X} (hp : ∀ n, s n ≫ p (n + 1) = p n)
    (hH : ∀ i (m : ℤ), ∃ N, ∀ n, N ≤ n → IsIso ((H i).map ((p n)⟦m⟧' ))) :
    ∃ b, Triangle.mk (telescopeMap.{w} W s) (Sigma.desc fun n => p n.down) b ∈ distTriang C := by
  let q : (∐ fun n : ULift.{w} ℕ => W n.down) ⟶ X := Sigma.desc fun n => p n.down
  obtain ⟨Z, a, b, hT⟩ := distinguished_cocone_triangle (telescopeMap.{w} W s)
  have hq : telescopeMap.{w} W s ≫ q = 0 := Sigma.hom_ext _ _ fun ⟨n⟩ => by
    simp [telescopeMap, q, hp, Preadditive.sub_comp]
  obtain ⟨f, hf⟩ : ∃ f : Z ⟶ X, q = a ≫ f := Triangle.yoneda_exact₂ _ hT q hq
  have : IsIso f := h.isIso_of_telescope hT fun i m => (hH i m).imp fun N hN n hn => by
    rw [Category.assoc, ← hf, Sigma.ι_desc]
    exact (ConcreteCategory.isIso_iff_bijective _).1 (hN n hn)
  exact ⟨inv f ≫ b, isomorphic_distinguished _ hT _ (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _)
    (asIso f).symm ((Category.comp_id _).trans (Category.id_comp _).symm)
      (((IsIso.comp_inv_eq f).2 hf).trans (Category.id_comp a).symm)
      ((congrArg (_ ≫ ·) (CategoryTheory.Functor.map_id _ _)).trans (Category.comp_id _)))⟩

variable {τ : ℕ → TStructure C} (hτ : ∀ m n, (τ m).ge n = (τ m).ge 0)
  (hmono : ∀ m, (τ (m + 1)).ge 0 ≤ (τ m).ge 0)

include hτ hmono

/-- **One step of the tower**: a truncation maps to the next one, and the cone lives in this step
alone. -/
theorem exists_truncLE_step (m : ℕ) (F : C) : ∃ (s : ((τ m).truncLE 0).obj F ⟶
      ((τ (m + 1)).truncLE 0).obj F) (Q : C) (g : ((τ (m + 1)).truncLE 0).obj F ⟶ Q)
      (δ : Q ⟶ (((τ m).truncLE 0).obj F)⟦(1 : ℤ)⟧),
    s ≫ ((τ (m + 1)).truncLEι 0).app F = ((τ m).truncLEι 0).app F ∧
      Triangle.mk s g δ ∈ distTriang C ∧ (τ m).ge 0 Q ∧ (τ (m + 1)).le 0 Q := by
  have hle (X : C) (hX : (τ m).IsLE X 0) : (τ (m + 1)).IsLE X 0 :=
    ((τ (m + 1)).isLE_iff_orthogonal 0 1 rfl X).2 fun Y f hY =>
      have : (τ m).IsGE Y 1 := ⟨hτ m 1 ▸ hmono m Y (hτ (m + 1) 1 ▸ hY.ge)⟩
      (τ m).zero f 0 1
  have hA := (τ m).isLE_truncLE_obj F 0 0 le_rfl
  have hA' := (τ (m + 1)).isLE_truncLE_obj F 0 0 le_rfl
  have := hle _ hA
  let s := (τ (m + 1)).liftTruncLE (((τ m).truncLEι 0).app F) 0
  have hs : s ≫ ((τ (m + 1)).truncLEι 0).app F = ((τ m).truncLEι 0).app F :=
    (τ (m + 1)).liftTruncLE_ι _ _
  obtain ⟨Q, g, δ, hT⟩ := distinguished_cocone_triangle s
  refine ⟨s, Q, g, δ, hs, hT, ?_, ?_⟩
  · refine (((τ m).isGE_iff_orthogonal (-1) 0 rfl Q).2 fun X f hX => ?_).ge
    have hX₀ := (τ m).isLE_of_le X (-1) 0
    have hX' := hle X hX₀
    have hfδ : f ≫ δ = 0 := by
      obtain ⟨u, hu⟩ := Triangle.coyoneda_exact₁ _ ((τ m).triangleLEGE_distinguished 0 1 rfl F)
        (f ≫ δ) (by
          have h₀ : δ ≫ s⟦(1 : ℤ)⟧' = 0 := comp_distTriang_mor_zero₃₁ _ hT
          change (f ≫ δ) ≫ (((τ m).truncLEι 0).app F)⟦(1 : ℤ)⟧' = 0
          rw [← hs, Functor.map_comp, Category.assoc, reassoc_of% h₀, zero_comp, comp_zero])
      have := (τ m).isGE_truncGE_obj F 1 1 le_rfl
      exact hu.trans ((congrArg (· ≫ _) ((τ m).zero (Y := ((τ m).truncGE 1).obj F) u (-1) 1)).trans
        zero_comp)
    obtain ⟨f', rfl⟩ : ∃ f' : X ⟶ ((τ (m + 1)).truncLE 0).obj F, f = f' ≫ g :=
      Triangle.coyoneda_exact₃ _ hT f hfδ
    have hf' : f' = (τ m).liftTruncLE (f' ≫ ((τ (m + 1)).truncLEι 0).app F) 0 ≫ s :=
      (τ (m + 1)).to_truncLE_obj_ext (by simp [hs])
    have h₀ : s ≫ g = 0 := comp_distTriang_mor_zero₁₂ _ hT
    rw [hf', Category.assoc, h₀, comp_zero]
  · have := (τ (m + 1)).isLE_shift (((τ m).truncLE 0).obj F) 0 1 (-1)
    exact ((τ (m + 1)).isLE₂ _ (rot_of_distTriang _ hT) 0 hA' ((τ (m + 1)).isLE_of_le
      ((((τ m).truncLE 0).obj F)⟦(1 : ℤ)⟧) (-1) 0)).le

variable [HasCoproducts.{w} C] {t : TStructure C} {ι : Type*} {H : ι → C ⥤ AddCommGrpCat.{v}}
  (h : IsReadOn t H) [∀ i, (H i).IsHomological]
  [∀ i, PreservesColimitsOfShape (Discrete (ULift.{w} ℕ)) (H i)]
  (hH : ∀ i, ∃ m, ∀ G, (τ m).ge 0 G → IsZero ((H i).obj G))

include h hH

/-- **An object is the telescope of its truncations** in the tower. -/
theorem exists_telescope_truncLE_of_tower (F : C)
    (s : ∀ m, ((τ m).truncLE 0).obj F ⟶ ((τ (m + 1)).truncLE 0).obj F)
    (hs : ∀ m, s m ≫ ((τ (m + 1)).truncLEι 0).app F = ((τ m).truncLEι 0).app F) :
    ∃ b, Triangle.mk (telescopeMap.{w} (fun m => ((τ m).truncLE 0).obj F) s)
      (Sigma.desc fun m => ((τ m.down).truncLEι 0).app F) b ∈ distTriang C := by
  refine h.exists_telescope_of_isIso (p := fun m => ((τ m).truncLEι 0).app F) hs fun i m =>
    (hH i).imp fun N hN n hn => ?_
  have hz (k : ℤ) : IsZero ((H i).obj ((((τ n).truncGE 1).obj F)⟦k⟧)) := by
    have : (τ n).IsGE (((τ n).truncGE 1).obj F) k :=
      ⟨(hτ n k).trans (hτ n 1).symm ▸ ((τ n).isGE_truncGE_obj F 1 1 le_rfl).ge⟩
    exact hN _ (antitone_nat_of_succ_le (f := fun m => (τ m).ge 0) hmono hn _
      ((τ n).isGE_shift (((τ n).truncGE 1).obj F) k k 0).ge)
  exact isIso_map_mor₁ (H i) ((τ n).triangleLEGE_distinguished 0 1 rfl F) (hz _) (hz _)

/-- **A compact object is one of its truncations** in the tower. -/
theorem exists_le_of_factorsFiniteSums {F : C} (hF : factorsFiniteSums.{w} C F) :
    ∃ m, (τ m).le 0 F := by
  choose s Q g δ hs _ _ _ using fun m => exists_truncLE_step hτ hmono m F
  obtain ⟨b, hT⟩ := exists_telescope_truncLE_of_tower hτ hmono h hH F s hs
  obtain ⟨m, r, hr⟩ := exists_comp_telescope_eq hT (hF _)
    ((factorsFiniteSums.{w} C).le_shift (-1 : ℤ) _ hF _) (𝟙 F)
  refine ⟨m, (((τ m).isLE_iff_orthogonal 0 1 rfl F).2 fun Y f hY => ?_).le⟩
  have := (τ m).isLE_truncLE_obj F 0 0 le_rfl
  rw [← Category.id_comp f, ← hr, Sigma.ι_desc, Category.assoc,
    (τ m).zero (((τ m).truncLEι 0).app F ≫ f) 0 1, comp_zero]

end SatakeTheory.MainEquivalence
