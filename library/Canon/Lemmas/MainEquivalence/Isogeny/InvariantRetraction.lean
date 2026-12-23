import Canon.MainEquivalence.FixedPart

/-!
# Maps back from a sum of translates

Let a finite group act on all objects of a category, and let maps to `Z E` be families of invariant
maps to translates of `e E`, naturally in `E`, by a map `v : e E ⟶ Z E`. Then there is a natural map
`t : Z E ⟶ e E` such that `v ≫ t` is the average of the group. On objects that have no invariant
maps to the other translates, `t ≫ v` is the identity.

## Main results

* `SatakeTheory.MainEquivalence.exists_natTrans_of_bijective_sum`: the map back.
-/

open CategoryTheory Category

namespace SatakeTheory.MainEquivalence

variable {k : Type*} [Field k] [CharZero k] {C : Type*} [Category* C] [Preadditive C] [Linear k C]
  [IsIdempotentComplete C] {Γ : Type*} [Group Γ] [Finite Γ] (ρ : Γ →* CatCenter C) {I : Type*}
  [Fintype I] {T : I → C ⥤ C} {S : Type*} [Category* S] {e Z : S ⥤ C} {v : e ⟶ Z}
  {ν : ∀ i E, (T i).obj (Z.obj E) ⟶ Z.obj E}

/-- **The map back** from a functor that is a sum of invariant parts of translates. -/
theorem exists_natTrans_of_bijective_sum
    (hν : ∀ i {E E' : S} (a : E ⟶ E'), (T i).map (Z.map a) ≫ ν i E' = ν i E ≫ Z.map a)
    (h : ∀ E A, Function.Bijective fun g : ∀ i, {g : A ⟶ (T i).obj (e.obj E) //
        ∀ z, g ≫ (ρ z).app _ = g} => ∑ i, (g i).1 ≫ (T i).map (v.app E) ≫ ν i E)
    {i₀ : I} (τ : 𝟭 C ≅ T i₀) (hτ : ∀ E, τ.hom.app (Z.obj E) ≫ ν i₀ E = 𝟙 _) :
    ∃ t : Z ⟶ e, (∀ E, v.app E ≫ t.app E = (centreAverage k ρ).app (e.obj E)) ∧
      ∀ E A, (∀ i, i ≠ i₀ → ∀ g : A ⟶ (T i).obj (e.obj E), (∀ z, g ≫ (ρ z).app _ = g) → g = 0) →
        ∀ w : A ⟶ Z.obj E, w ≫ t.app E ≫ v.app E = w := by
  choose g hg using fun E => (h E (Z.obj E)).2 (𝟙 _)
  dsimp only at hg
  have hw {E A} (w : A ⟶ Z.obj E) :
      ∑ i, (w ≫ (g E i).1) ≫ (T i).map (v.app E) ≫ ν i E = w := by
    simpa only [assoc, Preadditive.comp_sum, comp_id] using congrArg (w ≫ ·) (hg E)
  have key {E A} {a b : ∀ i, A ⟶ (T i).obj (e.obj E)} (ha : ∀ i z, a i ≫ (ρ z).app _ = a i)
      (hb : ∀ i z, b i ≫ (ρ z).app _ = b i)
      (hab : ∑ i, a i ≫ (T i).map (v.app E) ≫ ν i E =
        ∑ i, b i ≫ (T i).map (v.app E) ≫ ν i E) (i : I) : a i = b i :=
    congrArg (fun g => (g i).1) ((h E A).1 (a₁ := fun i => ⟨a i, ha i⟩) (a₂ := fun i => ⟨b i, hb i⟩)
      hab)
  have hn {E E' : S} (a : E ⟶ E') : Z.map a ≫ (g E' i₀).1 = (g E i₀).1 ≫ (T i₀).map (e.map a) := by
    refine key (a := fun i => Z.map a ≫ (g E' i).1) (b := fun i => (g E i).1 ≫ (T i).map (e.map a))
      (fun i z => ?_) (fun i z => ?_) ((hw _).trans ((id_comp _).symm.trans ?_)) i₀
    · rw [assoc, (g E' i).2 z]
    · rw [assoc, CatCenter.naturality, reassoc_of% (g E i).2 z]
    · rw [← hg E, Preadditive.sum_comp]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [assoc, assoc, assoc, ← hν, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc,
        v.naturality]
  obtain ⟨t, ht⟩ : ∃ t : Z ⟶ e, ∀ E, t.app E = (g E i₀).1 ≫ τ.inv.app (e.obj E) := by
    refine ⟨⟨fun E => (g E i₀).1 ≫ τ.inv.app (e.obj E), fun E E' a => ?_⟩, fun _ => rfl⟩
    rw [← assoc, hn, assoc, assoc]
    exact congrArg ((g E i₀).1 ≫ ·) (τ.inv.naturality (e.map a))
  have hv (E) : τ.hom.app (e.obj E) ≫ (T i₀).map (v.app E) ≫ ν i₀ E = v.app E := by
    rw [← NatTrans.naturality_assoc, hτ]
    exact comp_id _
  refine ⟨t, fun E => ?_, fun E A hA w => ?_⟩
  · classical
    have hZ (z) : (ρ z).app (Z.obj E) = 𝟙 _ := by
      refine (hw _).symm.trans (Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (hg E))
      rw [← CatCenter.naturality, (g E i).2 z]
    let m : e.obj E ⟶ (T i₀).obj (e.obj E) := (centreAverage k ρ).app (e.obj E) ≫ τ.hom.app _
    have hm (z) : m ≫ (ρ z).app _ = m := by
      refine (assoc _ _ _).trans ((congrArg (_ ≫ ·) (CatCenter.naturality _ _)).trans ?_)
      exact (assoc _ _ _).symm.trans (congrArg (· ≫ τ.hom.app _) (by
        rw [← CatCenter.mul_app, centreAverage_mul]))
    let b : ∀ i, e.obj E ⟶ (T i).obj (e.obj E) := Pi.single i₀ m
    have hb₀ : b i₀ = m := Pi.single_eq_same (M := fun i => e.obj E ⟶ (T i).obj (e.obj E)) i₀ m
    have hb (i) (hi : i ≠ i₀) : b i = 0 :=
      Pi.single_eq_of_ne (M := fun i => e.obj E ⟶ (T i).obj (e.obj E)) hi m
    have h₀ : v.app E ≫ (g E i₀).1 = m := by
      refine (key (a := fun i => v.app E ≫ (g E i).1) (b := b) (fun i z => ?_) (fun i z => ?_) ?_
        i₀).trans hb₀
      · rw [assoc, (g E i).2 z]
      · obtain rfl | hi := eq_or_ne i i₀
        · rw [hb₀, hm]
        · rw [hb i hi, Limits.zero_comp]
      · refine (hw _).trans ?_
        rw [Finset.sum_eq_single i₀ (fun i _ hi => by rw [hb i hi, Limits.zero_comp])
          fun h => (h (Finset.mem_univ _)).elim, hb₀]
        refine Eq.trans ?_ (assoc _ _ _).symm
        rw [hv, ← CatCenter.naturality, ← fixedPartπ_ι]
        exact (comp_fixedPartπ_ι k ρ fun z => by rw [hZ, comp_id]).symm
    rw [ht, ← assoc, h₀, assoc, Iso.hom_inv_id_app]
    exact comp_id _
  · refine Eq.trans ?_ (hw w)
    rw [Finset.sum_eq_single i₀ (fun i _ hi => ?_) fun h => (h (Finset.mem_univ _)).elim, ht]
    · have hv' : τ.inv.app (e.obj E) ≫ v.app E = (T i₀).map (v.app E) ≫ ν i₀ E :=
        (congrArg (τ.inv.app _ ≫ ·) (hv E)).symm.trans (Iso.inv_hom_id_app_assoc ..)
      simp only [assoc, hv']
    · exact (congrArg (· ≫ _) (hA i hi _ fun z => by rw [assoc, (g E i).2 z])).trans
        Limits.zero_comp

/-- The map back, for pullbacks of the values of a functor. -/
theorem exists_natTrans_of_bijective_sum_comp {S' D : Type*} [Category* S'] [Category* D]
    {F : S ⥤ S'} {G : S' ⥤ D} {P : D ⥤ C} {v : e ⟶ F ⋙ G ⋙ P} (ν : ∀ i, P ⋙ T i ⟶ P)
    (h : ∀ E A, Function.Bijective fun g : ∀ i, {g : A ⟶ (T i).obj (e.obj E) //
        ∀ z, g ≫ (ρ z).app _ = g} =>
      ∑ i, (g i).1 ≫ (T i).map (v.app E) ≫ (ν i).app (G.obj (F.obj E)))
    {i₀ : I} (τ : 𝟭 C ≅ T i₀) (hτ : ∀ N, τ.hom.app (P.obj N) ≫ (ν i₀).app N = 𝟙 _) :
    ∃ t : F ⋙ G ⋙ P ⟶ e, (∀ E, v.app E ≫ t.app E = (centreAverage k ρ).app (e.obj E)) ∧
      ∀ E A, (∀ i, i ≠ i₀ → ∀ g : A ⟶ (T i).obj (e.obj E), (∀ z, g ≫ (ρ z).app _ = g) → g = 0) →
        ∀ w : A ⟶ P.obj (G.obj (F.obj E)), w ≫ t.app E ≫ v.app E = w :=
  exists_natTrans_of_bijective_sum (ν := fun i E => (ν i).app (G.obj (F.obj E))) ρ
    (fun i _ _ a => (ν i).naturality (G.map (F.map a))) h τ fun E => hτ (G.obj (F.obj E))

end SatakeTheory.MainEquivalence
