import Canon.Lemmas.SatakeTheory.CoarseFunctor.Cover.Coordinates

/-!
# Families of coordinates from their coefficients

Finitely many maps from the unit to an object `C` of a triangulated monoidal category are the
coefficients of a family of coordinates.  Its members are the cofibres of the maps given by parts of
the coefficients.

## Main results

* `SatakeTheory.CoarseFunctor.exists_coordinateFamily`
-/

universe v u

open CategoryTheory Limits MonoidalCategory Pretriangulated

namespace SatakeTheory.CoarseFunctor

variable {D : Type u} [Category.{v} D] [HasShift D ℤ] [HasZeroObject D] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

/-- The triangle of a summand. -/
theorem distinguished_of_summand {X Y Z : D} {f : X ⟶ Y} {g : Y ⟶ Z} {r : Y ⟶ X} {s : Z ⟶ Y}
    (hf : f ≫ r = 𝟙 X) (hg : s ≫ g = 𝟙 Z) (hfg : f ≫ g = 0) (h : r ≫ f + g ≫ s = 𝟙 Y) :
    Triangle.mk f g (0 : Z ⟶ X⟦(1 : ℤ)⟧) ∈ distTriang D := by
  have h₀ : s ≫ r = 0 := by
    have h₁ : s ≫ (r ≫ f + g ≫ s) = s := by rw [h, Category.comp_id]
    rw [Preadditive.comp_add, ← Category.assoc, ← Category.assoc, hg, Category.id_comp,
      add_eq_right] at h₁
    rw [← Category.comp_id (s ≫ r), ← hf, ← Category.assoc, h₁, zero_comp]
  let e : Y ≅ X ⊞ Z := ⟨biprod.lift r g, biprod.desc f s, by rw [biprod.lift_desc, h], by
    ext <;> simp [hf, hg, hfg, h₀]⟩
  refine isomorphic_distinguished _ (binaryBiproductTriangle_distinguished X Z) _
    (Triangle.isoMk _ _ (Iso.refl _) e (Iso.refl _) ?_ ?_ ?_)
  · change f ≫ biprod.lift r g = 𝟙 X ≫ biprod.inl
    ext <;> simp [hf, hfg]
  · change g ≫ 𝟙 Z = biprod.lift r g ≫ biprod.snd
    simp
  · exact zero_comp.trans comp_zero.symm

variable [IsTriangulated D] [MonoidalCategory D]

/-- **Coordinates from coefficients.**  The members of the family are the cofibres of the maps given
by the coefficients outside a set.  If they receive no maps from the suspension of the unit, then
removing coordinates is functorial. -/
theorem exists_coordinateFamily {ι : Type*} [DecidableEq ι] [Fintype ι] {C : D}
    (c : ι → (𝟙_ D ⟶ C)) : ∃ (F : CoordinateFamily D ι) (p : ∀ I, C ⟶ F.obj I),
      (∀ (I J) (h : I ⊆ J), p J ≫ F.res h = p I) ∧
      (∀ (I i) (h : i ∈ I), c i ≫ p I = F.coeff h) ∧
      (∀ I : Finset ι, ∃ δ,
        Triangle.mk (biproduct.desc fun i : {i // i ∉ I} => c i) (p I) δ ∈ distTriang D) ∧
      ∀ I : Finset ι, (∀ f : (𝟙_ D)⟦(1 : ℤ)⟧ ⟶ F.obj I, f = 0) →
        F.res (Finset.Subset.refl I) = 𝟙 _ ∧
        ∀ (J K) (h : I ⊆ J) (h' : J ⊆ K), F.res h' ≫ F.res h = F.res (h.trans h') := by
  let S (I : Finset ι) : D := ⨁ fun _ : {i // i ∉ I} => 𝟙_ D
  let d (I : Finset ι) : S I ⟶ C := biproduct.desc fun i => c i
  choose K p δ hK using fun I => distinguished_cocone_triangle (d I)
  have h (I J : Finset ι) (hIJ : I ⊆ J) : ∃ f : K J ⟶ K I, p J ≫ f = p I ∧
      ∀ i ∉ I, J = insert i I → ∃ ε, Triangle.mk (c i ≫ p J) f ε ∈ distTriang D := by
    let a : S J ⟶ S I :=
      biproduct.desc fun j => biproduct.ι (fun _ => 𝟙_ D) ⟨j, fun h => j.2 (hIJ h)⟩
    have ha : a ≫ d I = d J := by
      ext j
      simp [a, d]
    have hp : d J ≫ p I = 0 := by
      have h : d I ≫ p I = 0 := comp_distTriang_mor_zero₁₂ _ (hK I)
      rw [← ha, Category.assoc, h, comp_zero]
    by_cases hi : ∃ i ∉ I, J = insert i I
    · obtain ⟨i, hi, rfl⟩ := hi
      let g : S I ⟶ 𝟙_ D := biproduct.π _ ⟨i, hi⟩
      let s : 𝟙_ D ⟶ S I := biproduct.ι (fun _ => 𝟙_ D) ⟨i, hi⟩
      let r : S I ⟶ S (insert i I) := biproduct.lift fun j =>
        biproduct.π _ ⟨j, fun h => j.2 (hIJ h)⟩
      have h : Triangle.mk a g 0 ∈ distTriang D := by
        have hr (j : {j // j ∉ insert i I}) : biproduct.ι (fun _ : {i // i ∉ I} => 𝟙_ D)
            ⟨j, fun h => j.2 (hIJ h)⟩ ≫ r = biproduct.ι (fun _ => 𝟙_ D) j := by
          ext k
          by_cases hjk : j = k
          · subst hjk
            simp [r]
          · simp [r, hjk, Subtype.coe_injective.ne hjk]
        have hg (j : {j // j ∉ insert i I}) : biproduct.ι (fun _ : {i // i ∉ I} => 𝟙_ D)
            ⟨j, fun h => j.2 (hIJ h)⟩ ≫ g = 0 :=
          biproduct.ι_π_ne _ fun h => j.2 (Finset.mem_insert.2 (.inl (congrArg Subtype.val h)))
        have hs' : s ≫ g = 𝟙 _ := biproduct.ι_π_self _ _
        have hs : s ≫ r = 0 := by
          ext k
          simpa [s, r] using biproduct.ι_π_ne _ fun h =>
            k.2 (Finset.mem_insert.2 (.inl (congrArg Subtype.val h).symm))
        have ha' (j : {j // j ∉ insert i I}) : biproduct.ι (fun _ => 𝟙_ D) j ≫ a =
            biproduct.ι (fun _ => 𝟙_ D) ⟨j, fun h => j.2 (hIJ h)⟩ := biproduct.ι_desc _ _
        refine distinguished_of_summand (r := r) (s := s) (biproduct.hom_ext' _ _ fun j => ?_)
          hs' (biproduct.hom_ext' _ _ fun j => ?_) (biproduct.hom_ext' _ _ fun j => ?_)
        · rw [← Category.assoc, ha', hr, Category.comp_id]
        · rw [← Category.assoc, ha', hg, comp_zero]
        · rw [Preadditive.comp_add, Category.comp_id]
          by_cases hj : (j : ι) = i
          · obtain rfl : j = ⟨i, hi⟩ := Subtype.ext hj
            change s ≫ r ≫ a + s ≫ g ≫ s = s
            rw [← Category.assoc, hs, zero_comp, zero_add, ← Category.assoc]
            rw [hs', Category.id_comp]
          · have hj' : (j : ι) ∉ insert i I := fun h => (Finset.mem_insert.1 h).elim hj j.2
            rw [← Category.assoc, ← Category.assoc, hr ⟨j, hj'⟩, hg ⟨j, hj'⟩, zero_comp, add_zero,
              ha']
      have o := Triangulated.someOctahedron ha h (hK I) (hK _)
      have ho : o.m₁ = c i ≫ p (insert i I) := by
        have h₁ : s ≫ g ≫ o.m₁ = s ≫ d I ≫ p (insert i I) := congrArg (s ≫ ·) o.comm₁
        simpa [s, g, d] using h₁
      refine ⟨o.m₃, o.comm₃, fun j hj hj' =>
        ⟨δ I ≫ (shiftFunctor D (1 : ℤ)).map g, ?_⟩⟩
      rw [← (Finset.insert_inj hi).1 hj', ← ho]
      exact o.mem
    · obtain ⟨f, hf⟩ := Triangle.yoneda_exact₂ _ (hK J) (p I) hp
      exact ⟨f, hf.symm, fun i h h' => (hi ⟨i, h, h'⟩).elim⟩
  choose res hres hres' using h
  have ext {I J : Finset ι} (hI : ∀ f : (𝟙_ D)⟦(1 : ℤ)⟧ ⟶ K I, f = 0) {f g : K J ⟶ K I}
      (hfg : p J ≫ f = p J ≫ g) : f = g := by
    obtain ⟨e, he⟩ : ∃ e : (S J)⟦(1 : ℤ)⟧ ⟶ K I, f - g = δ J ≫ e :=
      Triangle.yoneda_exact₃ _ (hK J) (f - g)
        (show p J ≫ (f - g) = 0 by rw [Preadditive.comp_sub, hfg, sub_self])
    have he₀ : e = 0 := (isColimitOfPreserves (shiftFunctor D (1 : ℤ))
      (biproduct.isColimit fun _ : {i // i ∉ J} => 𝟙_ D)).hom_ext fun _ =>
        (hI _).trans (hI _).symm
    rw [← sub_eq_zero, he, he₀, comp_zero]
  refine ⟨⟨K, fun h => res _ _ h, fun {i I} _ => c i ≫ p I, fun h hi => ?_, fun {i I} hi =>
    hres' _ _ (Finset.subset_insert i I) i hi rfl⟩, p, hres, fun _ _ _ => rfl, fun I => ⟨_, hK I⟩,
    fun I hI => ⟨ext hI ((hres I I _).trans (Category.comp_id _).symm), fun J L h h' =>
      ext hI ?_⟩⟩
  · rw [Category.assoc, hres]
  · rw [hres, ← Category.assoc, hres, hres]

end SatakeTheory.CoarseFunctor
