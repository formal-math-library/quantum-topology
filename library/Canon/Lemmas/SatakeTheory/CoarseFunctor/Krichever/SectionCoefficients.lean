import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.LocalCouniversal
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.SectionStages
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.CategoryTheory.Shift.Adjunction

/-!
# Comparing objects by the coefficients of their sections

Let `H` be a functor of triangulated categories, like the fibre at a point, that factors through
restrictions `F j`, like those to the members of a cover that contain the point.  Let the sections
over the members be the maps from the restrictions of one object `P`.  Vectors in the fibre of `P`
give coefficients of the sections.  An object `A` in degree zero is the cohomology of `B` in degree
zero if the coefficients of the sections of `A` and of `B`, with values in one object, determine
the sections and are the same.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.fibreMapOn`: the map of fibres of a map over a member of the cover.
* `SatakeTheory.CoarseFunctor.exists_iso_of_sectionCoefficients`: the comparison.
-/

open CategoryTheory Limits Pretriangulated Triangulated

noncomputable section

namespace SatakeTheory.CoarseFunctor

section Fibre

variable {T S D : Type*} [Category* T] [Category* S] [Category* D] {F : T ⥤ S} {G : S ⥤ D}
  {H : T ⥤ D} (φ : F ⋙ G ≅ H) {K L M : T}

/-- The map of the values of `H` given by a map after the restriction `F`. -/
def fibreMapOn (v : F.obj K ⟶ F.obj L) : H.obj K ⟶ H.obj L :=
  φ.inv.app K ≫ G.map v ≫ φ.hom.app L

/-- The value of a composite with a map before the restriction. -/
theorem fibreMapOn_comp_map (v : F.obj K ⟶ F.obj L) (f : L ⟶ M) :
    fibreMapOn φ (v ≫ F.map f) = fibreMapOn φ v ≫ H.map f := by
  have h := φ.hom.naturality f
  rw [Functor.comp_map] at h
  rw [fibreMapOn, fibreMapOn, Functor.map_comp, Category.assoc, Category.assoc, Category.assoc, h]

/-- **Maps to a couniversal object** are the maps of the fibres. -/
theorem bijective_fibreMapOn {R : S ⥤ T} (adj : F ⊣ R) [R.Full] [R.Faithful] {I : T} {Q : D}
    {κ : H.obj I ⟶ Q} (hκ : ∀ K, Function.Bijective fun f : K ⟶ I => H.map f ≫ κ) (K : T) :
    Function.Bijective fun v : F.obj K ⟶ F.obj I => fibreMapOn φ v ≫ κ := by
  have h := bijective_of_couniversal adj G (κ := φ.hom.app I ≫ κ) (fun K => by
    have h₁ : (fun f : K ⟶ I => G.map (F.map f) ≫ φ.hom.app I ≫ κ) =
        (φ.app K).homFromEquiv.symm ∘ fun f => H.map f ≫ κ := funext fun f => by
      simpa using φ.hom.naturality_assoc f κ
    rw [h₁]
    exact (φ.app K).homFromEquiv.symm.bijective.comp (hκ K)) K
  convert (φ.app K).homFromEquiv.bijective.comp h using 2 with v
  simp [fibreMapOn]

end Fibre

universe w

variable {T : Type*} [Category* T] [Preadditive T] [HasZeroObject T] [HasShift T ℤ]
  [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T] {t : TStructure T} {J : Type*}
  {S : J → Type*} [∀ j, Category* (S j)] {F : ∀ j, T ⥤ S j} {E : ∀ j, S j ⥤ AddCommGrpCat.{w}}
  [∀ j, (F j ⋙ E j).IsHomological] {D : Type*} [Category* D] [Preadditive D] [HasFiniteBiproducts D]
  [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] {H : T ⥤ D} [H.CommShift ℤ]
  [H.IsLeftAdjoint] {G : ∀ j, S j ⥤ D} (φ : ∀ j, F j ⋙ G j ≅ H)

/-- **Objects with the same coefficients of sections**: one in degree zero is the truncation of the
other. -/
theorem exists_iso_of_sectionCoefficients (ht : ReadsDegrees t fun j => F j ⋙ E j)
    (hF : ∀ j, ∃ (R : S j ⥤ T) (_ : F j ⊣ R), R.Full ∧ R.Faithful) {P : T}
    (e : ∀ j, (E j).obj ((F j).obj P))
    (he : ∀ j K, Function.Bijective fun v : (F j).obj P ⟶ K => (E j).map v (e j))
    {κ : Type*} {U : D} {c : κ → (U ⟶ H.obj P)}
    (hc : ∀ Q (g g' : H.obj P ⟶ Q), (∀ i, c i ≫ g = c i ≫ g') → g = g')
    {ν : Type} [Finite ν] {Q : D} (hQ : ∀ m < (0 : ℤ), ∀ f : U ⟶ Q⟦m⟧, f = 0)
    {A B : T} (hA : t.IsLE A 0) (hA' : t.IsGE A 0) (r : ν → (H.obj A ⟶ Q))
    (r' : ν → (H.obj B ⟶ Q))
    (hr : ∀ j, Function.Injective fun (v : (F j).obj P ⟶ (F j).obj A) (p : κ × ν) =>
      c p.1 ≫ fibreMapOn (φ j) v ≫ r p.2)
    (hr' : ∀ j, Function.Injective fun (v : (F j).obj P ⟶ (F j).obj B) (p : κ × ν) =>
      c p.1 ≫ fibreMapOn (φ j) v ≫ r' p.2)
    (h : ∀ j, (Set.range fun (v : (F j).obj P ⟶ (F j).obj A) (p : κ × ν) =>
        c p.1 ≫ fibreMapOn (φ j) v ≫ r p.2) =
      Set.range fun (v : (F j).obj P ⟶ (F j).obj B) (p : κ × ν) =>
        c p.1 ≫ fibreMapOn (φ j) v ≫ r' p.2) :
    ∃ q : ν → (H.obj ((t.truncGE 0).obj ((t.truncLE 0).obj B)) ⟶ Q),
      (∀ i, H.map ((t.truncGEπ 0).app _) ≫ q i = H.map ((t.truncLEι 0).app B) ≫ r' i) ∧
      ∃! f : A ≅ (t.truncGE 0).obj ((t.truncLE 0).obj B), ∀ i, H.map f.hom ≫ q i = r i := by
  let Q' : D := ⨁ fun _ : ν => Q
  let adj := Adjunction.ofIsLeftAdjoint H
  let := adj.rightAdjointCommShift ℤ
  let I := H.rightAdjoint.obj Q'
  have hκ (Q : D) (K : T) : Function.Bijective fun f : K ⟶ H.rightAdjoint.obj Q =>
      H.map f ≫ adj.counit.app Q := (adj.homEquiv K Q).symm.bijective
  have hinj (j) (Q : D) (K : T) : Function.Injective
      fun v : (F j).obj K ⟶ (F j).obj (H.rightAdjoint.obj Q) =>
        fibreMapOn (φ j) v ≫ adj.counit.app Q := by
    obtain ⟨R, b, _, _⟩ := hF j
    exact (bijective_fibreMapOn (φ j) b (hκ Q) K).1
  -- the common object is in degrees at least zero
  have hQ' (m : ℤ) (hm : m < 0) (f : U ⟶ Q'⟦m⟧) : f = 0 := by
    have := Fintype.ofFinite ν
    have e : ∑ v, biproduct.π (fun _ : ν => Q) v ≫ biproduct.ι (fun _ : ν => Q) v = 𝟙 Q' :=
      biproduct.total
    rw [← Category.comp_id f, ← (shiftFunctor D m).map_id, ← e, Functor.map_sum,
      Preadditive.comp_sum]
    refine Finset.sum_eq_zero fun v _ => ?_
    rw [Functor.map_comp, ← Category.assoc, hQ m hm (f ≫ _), zero_comp]
  have hI : t.IsGE I 0 := by
    refine ⟨(ht.ge_iff I).2 fun j m hm => @AddCommGrpCat.isZero_of_subsingleton _ ⟨fun u v => ?_⟩⟩
    obtain ⟨u, rfl⟩ := (he j _).2 u
    obtain ⟨v, rfl⟩ := (he j _).2 v
    refine congrArg (fun v => (E j).map v (e j)) ?_
    rw [← cancel_mono ((F j).map ((H.rightAdjoint.commShiftIso m).inv.app Q'))]
    refine hinj j _ _ (hc _ _ _ fun i => ?_)
    rw [hQ' m hm (c i ≫ _), hQ' m hm (c i ≫ _)]
  -- coefficients and maps to the common object
  let a {K : T} (g : ν → (H.obj K ⟶ Q)) : K ⟶ I := adj.homEquiv _ _ (biproduct.lift g)
  have ha' {K : T} (g : ν → (H.obj K ⟶ Q)) (i : ν) :
      H.map (a g) ≫ adj.counit.app Q' ≫ biproduct.π _ i = g i := by
    rw [← Category.assoc]
    exact (congrArg (· ≫ _) ((adj.homEquiv _ _).symm_apply_apply _)).trans (biproduct.lift_π _ _)
  have ha {K : T} (g : ν → (H.obj K ⟶ Q)) {j} (v : (F j).obj P ⟶ (F j).obj K) (i : ν) :
      (fibreMapOn (φ j) (v ≫ (F j).map (a g)) ≫ adj.counit.app Q') ≫ biproduct.π _ i =
        fibreMapOn (φ j) v ≫ g i := by
    rw [fibreMapOn_comp_map, Category.assoc, Category.assoc, ha']
  have hcoef {K K' : T} (g : ν → (H.obj K ⟶ Q)) (g' : ν → (H.obj K' ⟶ Q)) {j}
      (v : (F j).obj P ⟶ (F j).obj K) (v' : (F j).obj P ⟶ (F j).obj K') :
      (fun p : κ × ν => c p.1 ≫ fibreMapOn (φ j) v ≫ g p.2) =
        (fun p => c p.1 ≫ fibreMapOn (φ j) v' ≫ g' p.2) ↔
      v ≫ (F j).map (a g) = v' ≫ (F j).map (a g') := by
    refine ⟨fun h => hinj j _ _ (biproduct.hom_ext _ _ fun i => ?_), fun h => funext fun p => ?_⟩
    · beta_reduce
      rw [ha, ha]
      exact hc _ _ _ fun l => congrFun h (l, i)
    · rw [← ha g v, ← ha g' v', h]
  have hsec {K : T} (g : ν → (H.obj K ⟶ Q)) {j} (v : (F j).obj P ⟶ (F j).obj K) :
      (F j ⋙ E j).map (a g) ((E j).map v (e j)) = (E j).map (v ≫ (F j).map (a g)) (e j) := by
    rw [(E j).map_comp]
    rfl
  have hinj' {K : T} {g : ν → (H.obj K ⟶ Q)} {j}
      (hg : Function.Injective fun (v : (F j).obj P ⟶ (F j).obj K) (p : κ × ν) =>
        c p.1 ≫ fibreMapOn (φ j) v ≫ g p.2) : Function.Injective ((F j ⋙ E j).map (a g)) := by
    intro u v huv
    obtain ⟨u, rfl⟩ := (he j _).2 u
    obtain ⟨v, rfl⟩ := (he j _).2 v
    beta_reduce at huv
    rw [hsec, hsec] at huv
    rw [hg ((hcoef g g u v).2 ((he j _).1 huv))]
  have hrange {K K' : T} {g : ν → (H.obj K ⟶ Q)} {g' : ν → (H.obj K' ⟶ Q)} {j}
      (h : (Set.range fun (v : (F j).obj P ⟶ (F j).obj K) (p : κ × ν) =>
        c p.1 ≫ fibreMapOn (φ j) v ≫ g p.2) ⊆ Set.range
          fun (v : (F j).obj P ⟶ (F j).obj K') (p : κ × ν) =>
            c p.1 ≫ fibreMapOn (φ j) v ≫ g' p.2) :
      Set.range ((F j ⋙ E j).map (a g)) ⊆ Set.range ((F j ⋙ E j).map (a g')) := by
    rintro _ ⟨u, rfl⟩
    obtain ⟨u, rfl⟩ := (he j _).2 u
    obtain ⟨u', hu'⟩ := h ⟨u, rfl⟩
    refine ⟨(E j).map u' (e j), ?_⟩
    beta_reduce
    rw [hsec, hsec, (hcoef g' g u' u).1 hu']
  obtain ⟨b, hb, hf⟩ := existsUnique_iso_trunc_of_range_map_eq ht hI hA hA' (a r) (a r')
    (fun j => hinj' (hr j)) (fun j => hinj' (hr' j))
    fun j => (hrange (h j).subset).antisymm (hrange (h j).superset)
  refine ⟨fun i => H.map b ≫ adj.counit.app Q' ≫ biproduct.π _ i, fun i => ?_,
    (existsUnique_congr fun f : A ≅ _ => ?_).1 hf⟩
  · rw [← H.map_comp_assoc, hb, H.map_comp, Category.assoc]
    exact congrArg (_ ≫ ·) (ha' r' i)
  · rw [← (hκ Q' A).1.eq_iff]
    refine ⟨fun h i => ?_, fun h => biproduct.hom_ext _ _ fun i => ?_⟩
    · rw [← H.map_comp_assoc, ← Category.assoc]
      exact (congrArg (· ≫ _) h).trans ((Category.assoc _ _ _).trans (ha' r i))
    · refine (Category.assoc _ _ _).trans (Eq.trans ?_
        ((Category.assoc _ _ _).trans (ha' r i)).symm)
      rw [H.map_comp, Category.assoc, h]

end SatakeTheory.CoarseFunctor

end
