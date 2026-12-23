import Canon.Lemmas.MainEquivalence.Hecke.Proofs.FurtherProducts
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.LetterKernels
import Canon.Lemmas.MainEquivalence.Reducible.SummedTuples

/-!
# Comparisons of sums of colours

Comparisons of two families of colours are the maps of their kernels, and they commute with maps of
colours if these maps of kernels do so.  So comparisons of the summands of a colour give one of the
sum, which commutes with products if those of the summands do.

## Main results

* `SatakeTheory.MainEquivalence.LetterKernels.commutes_iff`: comparisons that commute with maps.
* `SatakeTheory.MainEquivalence.LetterKernels.exists_of_sum`: comparisons of sums.
* `SatakeTheory.MainEquivalence.LetterKernels.isIso_map_of_sum`: where they are isomorphisms.
* `SatakeTheory.MainEquivalence.LetterKernels.commutes_of_sum`: their products.
-/

universe u

open CategoryTheory InfinityCat LanglandsStatement LanglandsStatement.HeckeActionOperad
open CategoryTheory.Functor (BaseChange)
open LanglandsTheory (IsNodeBijective)
open SatakeTheory.ModuleFibre (mapOperation)

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {Q : Type (u + 1)} [Category.{u} Q]
  {q : Q ⥤ Operation HeckeActionOperad.toFinPtd.{u + 1} × CommAlgCat.{u} k}
  {hlift : ∀ (a : Q) {d : Operation HeckeActionOperad.toFinPtd.{u + 1} × CommAlgCat.{u} k}
    (f : q.obj a ⟶ d), ∃ (b : Q) (φ : a ⟶ b), q.IsHomLift f φ}
  {hfac : ∀ {a b c : Q} (φ : a ⟶ b) (g : a ⟶ c) (w : q.obj b ⟶ q.obj c),
    q.map φ ≫ w = q.map g → ∃! χ : b ⟶ c, q.map χ = w ∧ φ ≫ χ = g}
  {𝒳₁ 𝒳₂ 𝒜₁ 𝒜₂ 𝒟 : Type*} [Category* 𝒳₁] [Category* 𝒳₂] [Category* 𝒜₁]
  [Category* 𝒜₂] [Category* 𝒟] {P₁ : 𝒳₁ ⥤ FactorisationOperad.{u + 1}}
  {P₂ : 𝒳₂ ⥤ FactorisationOperad.{u + 1}} {R₁ : ColourReadings hlift hfac P₁}
  {R₂ : ColourReadings hlift hfac P₂} {n : ℕ}
  {Ω : 𝒟 ⥤ ((SSet.truncation 2).obj (ImagedTuples hlift hfac
    (mapOperation (heckeMap.{u + 1} n)).toOperationObj)).HomotopyCategory}
  {c₁ : 𝒜₁ ⥤ 𝒳₁} {c₂ : 𝒜₂ ⥤ 𝒳₂} {𝒦₁ : 𝒜₁ ⥤ 𝒟} {𝒦₂ : 𝒜₂ ⥤ 𝒟}

namespace LetterKernels

variable (hE : ∀ {ρ σ : ModuleOperation.{u + 1}} (o : ρ ⟶ σ), IsNodeBijective o →
    (pullImaged (hlift := hlift) (hfac := hfac) (ModuleOperation.toOperation.map o)).IsEquivalence)
  (H₁ : R₁.IsRead) (H₂ : R₂.IsRead) (hP : R₁.HasProducts) (hΩ : IsKernelFunctor Ω)
  (l₁ : LetterKernels R₁ c₁ 𝒦₁ Ω) (l₂ : LetterKernels R₂ c₂ 𝒦₂ Ω)

include hE H₁ H₂ in
/-- Comparisons with the same map of kernels are equal. -/
theorem ext_kernelMap {A : 𝒜₁} {B : 𝒜₂} {c d : ColourComparison R₁ R₂ (c₁.obj A) (c₂.obj B)}
    (h : kernelMap hΩ l₁ l₂ c = kernelMap hΩ l₁ l₂ d) : c = d :=
  (bijective_kernelMap hE H₁ H₂ hΩ l₁ l₂ A B).1 h

include hE H₁ H₂ hP in
/-- **Comparisons commute with maps of colours** if their maps of kernels do so. -/
theorem commutes_iff {A A' : 𝒜₁} {B B' : 𝒜₂} {c : ColourComparison R₁ R₂ (c₁.obj A) (c₂.obj B)}
    {d : ColourComparison R₁ R₂ (c₁.obj A') (c₂.obj B')} {f : A ⟶ A'} {g : B ⟶ B'} :
    c.Commutes d (c₁.map f) (c₂.map g) ↔
      𝒦₁.map f ≫ kernelMap hΩ l₁ l₂ d = kernelMap hΩ l₁ l₂ c ≫ 𝒦₂.map g := by
  have hf := l₁.isHomLift f
  have hg := l₂.isHomLift g
  have h₀ : P₁.IsStronglyCocartesian (𝟙 (heckeObject n).points) (𝟙 (c₁.obj A)) := by
    have := IsHomLift.id (l₁.obj_eq A)
    exact Functor.IsStronglyCocartesian.of_isIso _ _ _
  have h₁ : c.trans (.ofHom (c₂.map (𝟙 B)) (l₂.isHomLift (𝟙 B))) = c := by
    refine ext_kernelMap hE H₁ H₂ hΩ l₁ l₂ ?_
    rw [kernelMap_trans hΩ l₁ l₂ l₂, kernelMap_ofHom, 𝒦₂.map_id, Category.comp_id]
  have h₂ : c.Commutes (c.trans (.ofHom (c₂.map g) hg)) (𝟙 _) (c₂.map g) := by
    have h : (ColourComparison.ofHom (R₁ := R₂) (c₂.map (𝟙 B)) (l₂.isHomLift (𝟙 B))).Commutes
        (.ofHom (c₂.map g) hg) (𝟙 _) (c₂.map g) :=
      ColourComparison.commutes_ofHom (by simp)
    have h' : c.Commutes c (𝟙 _) (𝟙 _) := c.commutes
    have h₂ : (c.trans (.ofHom (c₂.map (𝟙 B)) (l₂.isHomLift (𝟙 B)))).Commutes
        (c.trans (.ofHom (c₂.map g) hg)) (𝟙 _) (c₂.map g) :=
      ColourComparison.Commutes.trans h' h h₀.toIsHomLift (IsHomLift.id (l₂.obj_eq B))
    rwa [h₁] at h₂
  have h₃ : c.Commutes (d.precomp (c₁.map f) hf) (𝟙 _) (c₂.map g) ↔
      c.Commutes d (c₁.map f) (c₂.map g) := by
    rw [ColourComparison.commutes_precomp_iff, Category.id_comp]
  rw [← h₃, ← kernelMap_ofHom hΩ l₁ f, ← kernelMap_ofHom hΩ l₂ g, ← kernelMap_trans,
    ← kernelMap_trans]
  refine ⟨fun h => congrArg (kernelMap hΩ l₁ l₂) ?_, fun h => ?_⟩
  · exact (ColourComparison.existsUnique_product hE H₁ H₂ hP
      (s := 𝟙 (heckeObject n).points) (fun i => congrArg some (Subsingleton.elim (α := Fin 1) i 0))
        c h₀ hg).unique h h₂
  · have e : d.precomp (c₁.map f) hf = c.trans (.ofHom (c₂.map g) hg) :=
      ext_kernelMap hE H₁ H₂ hΩ l₁ l₂ h
    rw [e]
    exact @h₂

section Sums

open Limits

variable [Preadditive 𝒜₁] [Preadditive 𝒟] [𝒦₁.Additive] {J : Type*} [Fintype J] {A : J → 𝒜₁}
  {b : Bicone A} {B : J → 𝒜₂} {B₀ : 𝒜₂} {t : ∀ j, B j ⟶ B₀}

include hE H₁ H₂ hP hΩ l₁ l₂

/-- Comparisons of the colour of a sum are determined by the summands. -/
theorem ext_of_sum {A₀ : 𝒜₁} {i : ∀ j, A j ⟶ A₀} {p : ∀ j, A₀ ⟶ A j}
    (h : ∑ j, p j ≫ i j = 𝟙 A₀)
    {c : ∀ j, ColourComparison R₁ R₂ (c₁.obj (A j)) (c₂.obj (B j))}
    {d d' : ColourComparison R₁ R₂ (c₁.obj A₀) (c₂.obj B₀)}
    (hd : ∀ j, (c j).Commutes d (c₁.map (i j)) (c₂.map (t j)))
    (hd' : ∀ j, (c j).Commutes d' (c₁.map (i j)) (c₂.map (t j))) : d = d' := by
  have h : ∑ j, 𝒦₁.map (p j ≫ i j) = 𝟙 _ := by rw [← 𝒦₁.map_sum, h, 𝒦₁.map_id]
  exact ext_kernelMap hE H₁ H₂ hΩ l₁ l₂ (IsSumFor.hom_ext h fun j =>
    ((commutes_iff hE H₁ H₂ hP hΩ l₁ l₂).1 (hd j)).trans
      ((commutes_iff hE H₁ H₂ hP hΩ l₁ l₂).1 (hd' j)).symm)

/-- **Comparisons of the summands** give one of the colour of the sum. -/
theorem exists_of_sum (c : ∀ j, ColourComparison R₁ R₂ (c₁.obj (A j)) (c₂.obj (B j))) :
    ∃ d : ColourComparison R₁ R₂ (c₁.obj b.pt) (c₂.obj B₀),
      ∀ j, (c j).Commutes d (c₁.map (b.ι j)) (c₂.map (t j)) := by
  obtain ⟨d, hd⟩ := (bijective_kernelMap hE H₁ H₂ hΩ l₁ l₂ b.pt B₀).2
    (∑ j, 𝒦₁.map (b.π j) ≫ kernelMap hΩ l₁ l₂ (c j) ≫ 𝒦₂.map (t j))
  refine ⟨d, fun j => (commutes_iff hE H₁ H₂ hP hΩ l₁ l₂).2 ?_⟩
  rw [hd, Preadditive.comp_sum, Finset.sum_eq_single j]
  · rw [← 𝒦₁.map_comp_assoc, bicone_ι_π_self, 𝒦₁.map_id, Category.id_comp]
  · intro j' _ hj
    rw [← 𝒦₁.map_comp_assoc, bicone_ι_π_ne _ hj.symm, 𝒦₁.map_zero, zero_comp]
  · exact fun h => absurd (Finset.mem_univ j) h

/-- A comparison of the colours of sums is an isomorphism where those of the summands are. -/
theorem isIso_map_of_sum [Preadditive 𝒜₂] [𝒦₂.Additive] {ℰ : Type*} [Category* ℰ] [Preadditive ℰ]
    (F : 𝒟 ⥤ ℰ) [F.Additive] {b' : Bicone B} (hb : ∑ j, b.π j ≫ b.ι j = 𝟙 b.pt)
    (hb' : ∑ j, b'.π j ≫ b'.ι j = 𝟙 b'.pt)
    {c : ∀ j, ColourComparison R₁ R₂ (c₁.obj (A j)) (c₂.obj (B j))}
    {d : ColourComparison R₁ R₂ (c₁.obj b.pt) (c₂.obj b'.pt)}
    (hd : ∀ j, (c j).Commutes d (c₁.map (b.ι j)) (c₂.map (b'.ι j)))
    (hc : ∀ j, IsIso (F.map (kernelMap hΩ l₁ l₂ (c j)))) :
    IsIso (F.map (kernelMap hΩ l₁ l₂ d)) := by
  refine isIso_of_sum (total_mapBicone (𝒦₁ ⋙ F) hb) (total_mapBicone (𝒦₂ ⋙ F) hb') hc fun j => ?_
  have h := (commutes_iff hE H₁ H₂ hP hΩ l₁ l₂).1 (hd j)
  exact (F.map_comp _ _).symm.trans ((congrArg F.map h).trans (F.map_comp _ _))

end Sums

section Products

variable [Preadditive 𝒜₁] [Preadditive 𝒟] [𝒦₁.Additive] {J : Type*} [Fintype J] {m : ℕ}
  {s : (heckeObject.{u + 1} m).points ⟶ (heckeObject n).points}
  (hs : ∀ i, s.index i = some (0 : Fin 1)) {T : J → 𝒳₁} {T₀ : 𝒳₁} {S : J → 𝒳₂} {S₀ : 𝒳₂}
  {f : ∀ j, T j ⟶ T₀} (hf : ∀ j, P₁.IsHomLift (𝟙 (heckeObject m).points) (f j))
  {g : ∀ j, S j ⟶ S₀} (hg : ∀ j, P₂.IsHomLift (𝟙 (heckeObject m).points) (g j))
  {A : J → 𝒜₁} {A₀ : 𝒜₁} {i : ∀ j, A j ⟶ A₀} {p : ∀ j, A₀ ⟶ A j} (h : ∑ j, p j ≫ i j = 𝟙 A₀)
  {B : J → 𝒜₂} {B₀ : 𝒜₂} {t : ∀ j, B j ⟶ B₀} {r : ∀ j, T j ⟶ c₁.obj (A j)} {r₀ : T₀ ⟶ c₁.obj A₀}
  (hr : ∀ j, P₁.IsStronglyCocartesian s (r j)) (hr₀ : P₁.IsStronglyCocartesian s r₀)
  {q : ∀ j, S j ⟶ c₂.obj (B j)} {q₀ : S₀ ⟶ c₂.obj B₀} (hq : ∀ j, P₂.IsHomLift s (q j))
  (hq₀ : P₂.IsHomLift s q₀) (e₁ : ∀ j, f j ≫ r₀ = r j ≫ c₁.map (i j))
  (e₂ : ∀ j, g j ≫ q₀ = q j ≫ c₂.map (t j)) {c : ∀ j, ColourComparison R₁ R₂ (T j) (S j)}
  {c' : ∀ j, ColourComparison R₁ R₂ (c₁.obj (A j)) (c₂.obj (B j))}
  {d : ColourComparison R₁ R₂ T₀ S₀} {d' : ColourComparison R₁ R₂ (c₁.obj A₀) (c₂.obj B₀)}

include hE H₁ H₂ hP hΩ l₁ l₂ hs hf hg h hr hr₀ hq hq₀ e₁ e₂

/-- **Comparisons of sums commute with products** if those of the summands do. -/
theorem commutes_of_sum (hc : ∀ j, (c j).Commutes (c' j) (r j) (q j))
    (hd : ∀ j, (c j).Commutes d (f j) (g j))
    (hd' : ∀ j, (c' j).Commutes d' (c₁.map (i j)) (c₂.map (t j))) : d.Commutes d' r₀ q₀ := by
  obtain ⟨e, he, -⟩ := ColourComparison.existsUnique_product hE H₁ H₂ hP hs d hr₀ hq₀
  obtain rfl : e = d' := by
    refine ext_of_sum hE H₁ H₂ hP hΩ l₁ l₂ h (c := c') (t := t) (fun j => ?_) hd'
    have h₁ : (c j).Commutes e (f j ≫ r₀) (g j ≫ q₀) :=
      ColourComparison.Commutes.comp (hd j) he (hf j) (hg j) hr₀.toIsHomLift hq₀
        fun i => hs i ▸ rfl
    rw [e₁, e₂, ← Category.id_comp (c₁.map (i j))] at h₁
    have := IsHomLift.id (l₁.obj_eq (A j))
    have h₂ : (c' j).Commutes e (𝟙 _ ≫ c₁.map (i j)) (c₂.map (t j)) :=
      ColourComparison.Commutes.of_comp hE H₁ H₂ hP (hc j) h₁ hs (hr j) (hq j)
        (t := 𝟙 (heckeObject n).points)
        (fun i => congrArg some (Subsingleton.elim (α := Fin 1) i 0))
        (Functor.IsStronglyCocartesian.of_isIso _ _ _) (l₂.isHomLift _) (l₁.isHomLift _)
    rwa [Category.id_comp] at h₂
  exact he

end Products

end LetterKernels

end SatakeTheory.MainEquivalence

end
