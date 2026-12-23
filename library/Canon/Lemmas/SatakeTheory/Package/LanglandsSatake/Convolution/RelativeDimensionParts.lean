import Canon.LanglandsSatake.CodimensionClasses
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.GraphFactorSmooth
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.ProductDimension

/-!
# The parts of constant relative dimension

For a map `f : X ⟶ Y` of varieties smooth over a field and an integer `r`, the points at which the
dimension of `X` exceeds that of `Y` at the image by `r` form an open and closed set. These parts
cover `X`, add up along composites and are pulled back along products with a fixed variety.

## Main definitions

* `LanglandsSatake.relativeDimensionPart f r`.

## Main results

* `LanglandsSatake.isClosed_relativeDimensionPart`, `LanglandsSatake.iSup_relativeDimensionPart`,
  `LanglandsSatake.finite_relativeDimensionPart_ne_bot`.
* `LanglandsSatake.relativeDimensionPart_comp`.
* `LanglandsSatake.relativeDimensionPart_prod_map_id`,
  `LanglandsSatake.relativeDimensionPart_prod_map_id_left`.
* `LanglandsSatake.codimensionLocus_eq_relativeDimensionPart`.
-/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry ClassicalLanglands TopologicalSpace

universe u

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

variable {k : Type u} [Field k] {X Y Z : Over (Spec (CommRingCat.of k))}

/-- The points of `X` at which the dimension of `X` exceeds the dimension of `Y` at the image by
`r`. -/
def relativeDimensionPart (f : X ⟶ Y) (r : ℤ) : X.left.Opens :=
  ⨆ (p : ℕ × ℕ) (_ : (p.1 : ℤ) - p.2 = r), dimensionPairLocus f p

/-- The classes of codimension `n` live on the part of relative dimension `δ + n`. -/
theorem codimensionLocus_eq_relativeDimensionPart [Smooth X.hom] [Smooth Y.hom] (f : X ⟶ Y)
    (δ n : ℕ) : codimensionLocus f δ n = relativeDimensionPart f (δ + n) :=
  iSup_congr fun p => iSup_congr_Prop (by omega) fun _ => rfl

/-- The part containing a point of given dimensions. -/
theorem mem_relativeDimensionPart_iff [Smooth X.hom] [Smooth Y.hom] (f : X ⟶ Y) {r : ℤ}
    {x : X.left} {m n : ℕ} (hm : x ∈ dimensionLocus X m) (hn : f.left x ∈ dimensionLocus Y n) :
    x ∈ relativeDimensionPart f r ↔ (m : ℤ) - n = r := by
  refine ⟨fun hx => ?_, fun h =>
    Opens.mem_iSup.2 ⟨(m, n), Opens.mem_iSup.2 ⟨h, hm, hn⟩⟩⟩
  obtain ⟨p, hp⟩ := Opens.mem_iSup.1 hx
  obtain ⟨hpr, hpm, hpn⟩ := Opens.mem_iSup.1 hp
  rw [dimensionLocus_unique hm hpm, dimensionLocus_unique hn hpn]
  exact hpr

/-- Every point of a smooth variety has a dimension. -/
theorem exists_mem_dimensionLocus [Smooth X.hom] (x : X.left) :
    ∃ m, x ∈ dimensionLocus X m :=
  Opens.mem_iSup.1 ((iSup_dimensionLocus X).ge (Opens.mem_top x))

/-- The parts are disjoint. -/
theorem pairwise_disjoint_relativeDimensionPart [Smooth X.hom] [Smooth Y.hom] (f : X ⟶ Y) :
    Pairwise fun r s => relativeDimensionPart f r ⊓ relativeDimensionPart f s = ⊥ :=
  fun r s hrs => eq_bot_iff.2 fun x ⟨hr, hs⟩ => by
    obtain ⟨m, hm⟩ := exists_mem_dimensionLocus (X := X) x
    obtain ⟨n, hn⟩ := exists_mem_dimensionLocus (X := Y) (f.left x)
    exact (hrs (((mem_relativeDimensionPart_iff f hm hn).1 hr).symm.trans
      ((mem_relativeDimensionPart_iff f hm hn).1 hs))).elim

/-- The parts cover. -/
theorem iSup_relativeDimensionPart [Smooth X.hom] [Smooth Y.hom] (f : X ⟶ Y) :
    ⨆ r, relativeDimensionPart f r = ⊤ :=
  eq_top_iff.2 fun x _ => by
    obtain ⟨m, hm⟩ := exists_mem_dimensionLocus (X := X) x
    obtain ⟨n, hn⟩ := exists_mem_dimensionLocus (X := Y) (f.left x)
    exact Opens.mem_iSup.2 ⟨_, (mem_relativeDimensionPart_iff f hm hn).2 rfl⟩

/-- The parts are closed. -/
theorem isClosed_relativeDimensionPart [Smooth X.hom] [Smooth Y.hom] (f : X ⟶ Y) (r : ℤ) :
    IsClosed (relativeDimensionPart f r : Set X.left) := by
  refine isClosed_iff_nhds.2 fun x hx => ?_
  obtain ⟨s, hs⟩ := Opens.mem_iSup.1 ((iSup_relativeDimensionPart f).ge (Opens.mem_top x))
  obtain ⟨y, hys, hyr⟩ := hx _ ((relativeDimensionPart f s).isOpen.mem_nhds hs)
  by_contra hxr
  have hne : s ≠ r := fun e => hxr (e ▸ hs)
  exact (pairwise_disjoint_relativeDimensionPart f hne).le ⟨hys, hyr⟩

/-- On a quasi-compact variety finitely many parts occur. -/
theorem finite_relativeDimensionPart_ne_bot [Smooth X.hom] [Smooth Y.hom] [CompactSpace X.left]
    (f : X ⟶ Y) : {r | relativeDimensionPart f r ≠ ⊥}.Finite := by
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun r => (relativeDimensionPart f r : Set X.left))
    (fun r => (relativeDimensionPart f r).isOpen) fun x _ => Set.mem_iUnion.2
      (Opens.mem_iSup.1 ((iSup_relativeDimensionPart f).ge (Opens.mem_top x)))
  refine t.finite_toSet.subset fun r hr => ?_
  obtain ⟨x, hx⟩ := (Opens.ne_bot_iff_nonempty _).1 hr
  obtain ⟨s, hs⟩ := Set.mem_iUnion.1 (ht (Set.mem_univ x))
  obtain ⟨hst, hxs⟩ := Set.mem_iUnion.1 hs
  by_contra hrt
  have hne : r ≠ s := fun e => hrt (e ▸ hst)
  exact (pairwise_disjoint_relativeDimensionPart f hne).le ⟨hx, hxs⟩

/-- Along a composite relative dimensions add. -/
theorem relativeDimensionPart_comp [Smooth X.hom] [Smooth Y.hom] [Smooth Z.hom] (f : X ⟶ Y)
    (g : Y ⟶ Z) (r : ℤ) : relativeDimensionPart (f ≫ g) r =
      ⨆ i, relativeDimensionPart f i ⊓ f.left ⁻¹ᵁ relativeDimensionPart g (r - i) := by
  ext x
  obtain ⟨m, hm⟩ := exists_mem_dimensionLocus (X := X) x
  obtain ⟨n, hn⟩ := exists_mem_dimensionLocus (X := Y) (f.left x)
  obtain ⟨l, hl⟩ := exists_mem_dimensionLocus (X := Z) (g.left (f.left x))
  have h₁ : x ∈ relativeDimensionPart (f ≫ g) r ↔ (m : ℤ) - l = r :=
    mem_relativeDimensionPart_iff _ hm hl
  simp only [SetLike.mem_coe, h₁, Opens.mem_iSup]
  refine ⟨fun h => ⟨m - n, (mem_relativeDimensionPart_iff f hm hn).2 rfl,
    (mem_relativeDimensionPart_iff g hn hl).2 (by omega)⟩, ?_⟩
  rintro ⟨i, hi, hj⟩
  have := (mem_relativeDimensionPart_iff f hm hn).1 hi
  have := (mem_relativeDimensionPart_iff g hn hl).1 hj
  omega

/-- The parts of a product with an identity on the right are preimages of parts. -/
theorem relativeDimensionPart_prod_map_id [Smooth X.hom] [Smooth Y.hom] (f : X ⟶ Y)
    {U : Over (Spec (CommRingCat.of k))} [Smooth U.hom] (r : ℤ) :
    relativeDimensionPart (prod.map f (𝟙 U)) r =
      (prod.fst : X ⨯ U ⟶ X).left ⁻¹ᵁ relativeDimensionPart f r := by
  have hXU : Smooth (X ⨯ U).hom := smooth_prod_hom ‹_› ‹_›
  have hYU : Smooth (Y ⨯ U).hom := smooth_prod_hom ‹_› ‹_›
  ext x
  obtain ⟨m, hm⟩ := exists_mem_dimensionLocus (X := X) ((prod.fst : X ⨯ U ⟶ X).left x)
  obtain ⟨n, hn⟩ := exists_mem_dimensionLocus (X := Y) (f.left ((prod.fst : X ⨯ U ⟶ X).left x))
  obtain ⟨l, hl⟩ := exists_mem_dimensionLocus (X := U) ((prod.snd : X ⨯ U ⟶ U).left x)
  have h₁ : (prod.map f (𝟙 U)).left x ∈ dimensionLocus (Y ⨯ U) (n + l) := by
    refine mem_dimensionLocus_prod ?_ ?_
    · have e := congrArg (fun t : X ⨯ U ⟶ Y => t.left x) (prod.map_fst f (𝟙 U))
      exact Eq.subst (motive := fun y => y ∈ dimensionLocus Y n) e.symm hn
    · have e := congrArg (fun t : X ⨯ U ⟶ U => t.left x)
        ((prod.map_snd f (𝟙 U)).trans (Category.comp_id _))
      exact Eq.subst (motive := fun y => y ∈ dimensionLocus U l) e.symm hl
  show x ∈ relativeDimensionPart _ r ↔
    (prod.fst : X ⨯ U ⟶ X).left x ∈ relativeDimensionPart f r
  rw [mem_relativeDimensionPart_iff _ (mem_dimensionLocus_prod hm hl) h₁,
    mem_relativeDimensionPart_iff f hm hn]
  omega

/-- The parts of a product with an identity on the left are preimages of parts. -/
theorem relativeDimensionPart_prod_map_id_left [Smooth X.hom] [Smooth Y.hom] (f : X ⟶ Y)
    {U : Over (Spec (CommRingCat.of k))} [Smooth U.hom] (r : ℤ) :
    relativeDimensionPart (prod.map (𝟙 U) f) r =
      (prod.snd : U ⨯ X ⟶ X).left ⁻¹ᵁ relativeDimensionPart f r := by
  have hUX : Smooth (U ⨯ X).hom := smooth_prod_hom ‹_› ‹_›
  have hUY : Smooth (U ⨯ Y).hom := smooth_prod_hom ‹_› ‹_›
  ext x
  obtain ⟨m, hm⟩ := exists_mem_dimensionLocus (X := X) ((prod.snd : U ⨯ X ⟶ X).left x)
  obtain ⟨n, hn⟩ := exists_mem_dimensionLocus (X := Y) (f.left ((prod.snd : U ⨯ X ⟶ X).left x))
  obtain ⟨l, hl⟩ := exists_mem_dimensionLocus (X := U) ((prod.fst : U ⨯ X ⟶ U).left x)
  have h₁ : (prod.map (𝟙 U) f).left x ∈ dimensionLocus (U ⨯ Y) (l + n) := by
    refine mem_dimensionLocus_prod ?_ ?_
    · have e := congrArg (fun t : U ⨯ X ⟶ U => t.left x)
        ((prod.map_fst (𝟙 U) f).trans (Category.comp_id _))
      exact Eq.subst (motive := fun y => y ∈ dimensionLocus U l) e.symm hl
    · have e := congrArg (fun t : U ⨯ X ⟶ Y => t.left x) (prod.map_snd (𝟙 U) f)
      exact Eq.subst (motive := fun y => y ∈ dimensionLocus Y n) e.symm hn
  show x ∈ relativeDimensionPart _ r ↔
    (prod.snd : U ⨯ X ⟶ X).left x ∈ relativeDimensionPart f r
  rw [mem_relativeDimensionPart_iff _ (mem_dimensionLocus_prod hl hm) h₁,
    mem_relativeDimensionPart_iff f hm hn]
  omega

end SatakePackage.LanglandsSatake
