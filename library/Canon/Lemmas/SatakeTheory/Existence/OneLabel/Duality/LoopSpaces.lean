import Canon.Lemmas.LanglandsSatake.Convolution.GraphSpaces
import Canon.Lemmas.LanglandsSatake.Convolution.SmoothAssociatorSystem
import Canon.Lemmas.SatakeTheory.Existence.DirectImage.IrreducibleProducts
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Duality.GraphComponent

/-!
# The spaces of graphs of loops

The irreducible component of the graph ambient that holds the graphs of loops is an open part of
it, hence a smooth space. The composition of graphs restricts to these parts: a pair of components
is irreducible, and its composites meet the component of the graphs of loops.

## Main definitions

* `SatakeTheory.loopSpace`, `SatakeTheory.loopι`: the component and its inclusion.
* `SatakeTheory.loopMult`: the composition on the components.

## Main results

* `SatakeTheory.loopMult_loopι`: it is the composition of graphs.
* `SatakeTheory.loopMult_assoc`: it is associative.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry ClassicalLanglands LanglandsSatake LanglandsStatement

/-- An associative composition restricts to an associative one on subobjects. -/
theorem LanglandsSatake.AssociatorSystem.assoc_of_mono {V : Type*} [Category* V] {M : V → Type*}
    [∀ P, Category* (M P)] [∀ P, Abelian (M P)] {Φ : PullbackSystem M} {E : ExternalSystem Φ}
    (N : AssociatorSystem E) {P Q R U W T P' Q' R' U' W' T' : V} {p : P ⟶ P'} {q : Q ⟶ Q'}
    {r : R ⟶ R'} {u : U ⟶ U'} {w : W ⟶ W'} {t : T ⟶ T'} [Mono t]
    {f : (E.tensor.obj Q).obj R ⟶ U} {f' : (E.tensor.obj Q').obj R' ⟶ U'}
    {g : (E.tensor.obj P).obj U ⟶ T} {g' : (E.tensor.obj P').obj U' ⟶ T'}
    {h : (E.tensor.obj P).obj Q ⟶ W} {h' : (E.tensor.obj P').obj Q' ⟶ W'}
    {l : (E.tensor.obj W).obj R ⟶ T} {l' : (E.tensor.obj W').obj R' ⟶ T'}
    (hf : f ≫ u = E.tmap q r ≫ f') (hg : g ≫ t = E.tmap p u ≫ g') (hh : h ≫ w = E.tmap p q ≫ h')
    (hl : l ≫ t = E.tmap w r ≫ l')
    (H : N.assocV P' Q' R' ≫ E.tmap (𝟙 _) f' ≫ g' = E.tmap h' (𝟙 _) ≫ l') :
    N.assocV P Q R ≫ E.tmap (𝟙 _) f ≫ g = E.tmap h (𝟙 _) ≫ l := by
  have c {A A' A'' B B' B'' : V} (a : A ⟶ A') (a' : A' ⟶ A'') (b : B ⟶ B') (b' : B' ⟶ B'') {Z : V}
      (z : (E.tensor.obj A'').obj B'' ⟶ Z) :
      E.tmap a b ≫ E.tmap a' b' ≫ z = E.tmap (a ≫ a') (b ≫ b') ≫ z :=
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ z) (E.tmap_comp a a' b b'))
  refine (cancel_mono t).1 ?_
  calc (N.assocV P Q R ≫ E.tmap (𝟙 _) f ≫ g) ≫ t
    _ = N.assocV P Q R ≫ E.tmap p (E.tmap q r) ≫ E.tmap (𝟙 _) f' ≫ g' := by
      rw [c, ← hf, Category.comp_id, ← Category.id_comp p, ← c, ← hg, Category.assoc,
        Category.assoc]
    _ = E.tmap (E.tmap p q) r ≫ E.tmap h' (𝟙 _) ≫ l' := by
      rw [← H, ← Category.assoc, ← N.assocV_naturality, Category.assoc]
    _ = (E.tmap h (𝟙 _) ≫ l) ≫ t := by
      rw [c, ← hh, Category.comp_id, ← Category.id_comp r, ← c, ← hl]
      exact (Category.assoc _ _ _).symm

namespace SatakeTheory

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)

open Classical in
/-- The irreducible component of the graph ambient that holds the graphs of loops, if there is
one. -/
def loopPart (a b : ℕ) : (graphAmbient ρ a b).left.Opens :=
  if h : ∃ V : (graphAmbient ρ a b).left.Opens, IsClosed (V : Set (graphAmbient ρ a b).left) ∧
      IsIrreducible (V : Set (graphAmbient ρ a b).left) ∧
        (graphLocus ρ a b : Set (graphAmbient ρ a b).left) ⊆ V then h.choose else ⊥

/-- The component of the graphs of loops as a smooth space. -/
def loopSpace (a b : ℕ) : SmoothSpace k where
  toOver := Over.mk ((loopPart ρ a b).ι ≫ (graphAmbient ρ a b).hom)
  smooth := by
    have := smooth_graphAmbient ρ a b
    exact inferInstanceAs (Smooth ((loopPart ρ a b).ι ≫ (graphAmbient ρ a b).hom))

/-- The inclusion of the component of the graphs of loops. -/
def loopι (a b : ℕ) : loopSpace ρ a b ⟶ graphSpace ρ a b :=
  ⟨Over.homMk (loopPart ρ a b).ι rfl, inferInstanceAs (Smooth (loopPart ρ a b).ι)⟩

/-- The component is an open part. -/
instance (a b : ℕ) : IsOpenImmersion (loopι ρ a b).map.left :=
  inferInstanceAs (IsOpenImmersion (loopPart ρ a b).ι)

variable {ρ} {a b c : ℕ}

/-- The component is closed and irreducible and holds the graphs of loops. -/
theorem IsSelfDual.loopPart_spec (hρ : IsSelfDual ρ) (hab : a ≤ b) :
    IsClosed (loopPart ρ a b : Set (graphAmbient ρ a b).left) ∧
      IsIrreducible (loopPart ρ a b : Set (graphAmbient ρ a b).left) ∧
        (graphLocus ρ a b : Set (graphAmbient ρ a b).left) ⊆ loopPart ρ a b := by
  have h := hρ.exists_graphComponent hab
  rw [loopPart, dif_pos h]
  exact h.choose_spec

/-- There are graphs of loops. -/
theorem nonempty_graphLocus (hab : a ≤ b) :
    (graphLocus ρ a b : Set (graphAmbient ρ a b).left).Nonempty := by
  obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le hab
  rw [coe_graphLocus]
  exact ⟨_, subset_closure ⟨⟨1, isBounded_one ρ N⟩, rfl⟩⟩

variable [IsAlgClosed k]

/-- Composites of graphs in the components lie in the component. -/
theorem IsSelfDual.range_loopComp_subset (hρ : IsSelfDual ρ) (hab : a ≤ b) (hbc : b ≤ c) :
    Set.range (SmoothSpace.prodMap (loopι ρ b c) (loopι ρ a b) ≫ graphMult ρ a b c).map.left ⊆
      loopPart ρ a c := by
  have hirr {a b : ℕ} (hab : a ≤ b) : IrreducibleSpace (loopSpace ρ a b).toOver.left :=
    isIrreducible_iff_irreducibleSpace.1 (hρ.loopPart_spec hab).2.1
  have h₁ := hirr hbc
  have h₂ := hirr hab
  have := irreducibleSpace_prod (loopSpace ρ b c).toOver (loopSpace ρ a b).toOver
  let i := SmoothSpace.prodMap (loopι ρ b c) (loopι ρ a b)
  have hc := (hρ.loopPart_spec (hab.trans hbc)).1
  rcases isClopen_iff.1 (⟨hc.preimage (i ≫ graphMult ρ a b c).map.left.continuous,
    (loopPart ρ a c).isOpen.preimage (i ≫ graphMult ρ a b c).map.left.continuous⟩ :
      IsClopen ((i ≫ graphMult ρ a b c).map.left ⁻¹' loopPart ρ a c)) with h | h
  · obtain ⟨x, hx⟩ := nonempty_graphLocus (ρ := ρ) hbc
    obtain ⟨y, hy⟩ := nonempty_graphLocus (ρ := ρ) hab
    obtain ⟨w, hw₁, hw₂⟩ := Scheme.exists_preimage_of_isPullback
      (isPullback_prod_left (loopSpace ρ b c).toOver (loopSpace ρ a b).toOver)
      ⟨x, (hρ.loopPart_spec hbc).2.2 hx⟩ ⟨y, (hρ.loopPart_spec hab).2.2 hy⟩ (Subsingleton.elim _ _)
    refine (h.le ((hρ.loopPart_spec (hab.trans hbc)).2.2
      (graphComp_mem_graphLocus ρ hab hbc (p := i.map.left w) ?_ ?_))).elim
    · have e := congrArg (fun f => f.left w)
        (prod.map_fst (loopι ρ b c).map (loopι ρ a b).map)
      exact (e.trans (congrArg (loopι ρ b c).map.left hw₁)).symm ▸ hx
    · have e := congrArg (fun f => f.left w)
        (prod.map_snd (loopι ρ b c).map (loopι ρ a b).map)
      exact (e.trans (congrArg (loopι ρ a b).map.left hw₂)).symm ▸ hy
  · rintro _ ⟨x, rfl⟩
    exact h.ge (Set.mem_univ x)

/-- **The composition of graphs restricts to the components of the graphs of loops.** -/
theorem IsSelfDual.exists_loopMult (hρ : IsSelfDual ρ) (hab : a ≤ b) (hbc : b ≤ c) :
    ∃ m : (loopSpace ρ b c).prod (loopSpace ρ a b) ⟶ loopSpace ρ a c,
      m ≫ loopι ρ a c = SmoothSpace.prodMap (loopι ρ b c) (loopι ρ a b) ≫ graphMult ρ a b c := by
  let g := SmoothSpace.prodMap (loopι ρ b c) (loopι ρ a b) ≫ graphMult ρ a b c
  let l := IsOpenImmersion.lift (loopPart ρ a c).ι g.map.left
    ((hρ.range_loopComp_subset hab hbc).trans (loopPart ρ a c).range_ι.ge)
  have hl : l ≫ (loopPart ρ a c).ι = g.map.left := IsOpenImmersion.lift_fac _ _ _
  have := MorphismProperty.IsStableUnderBaseChange.hasOfPostcompProperty_monomorphisms
    (P := @Smooth.{u})
  refine ⟨⟨Over.homMk l ?_, ?_⟩, SmoothSpace.hom_ext (Over.OverMorphism.ext hl)⟩
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hl).trans (Over.w g.map))
  · exact MorphismProperty.of_postcomp (W := @Smooth.{u}) (W' := .monomorphisms _) l
      (loopPart ρ a c).ι (inferInstanceAs (Mono (loopPart ρ a c).ι)) (hl ▸ g.smooth)

variable [CharZero k]

/-- The composition of graphs of loops. -/
def loopMult (hρ : IsSelfDual ρ) (hab : a ≤ b) (hbc : b ≤ c) :
    ((smoothExternalSystem k).tensor.obj (loopSpace ρ b c)).obj (loopSpace ρ a b) ⟶
      loopSpace ρ a c :=
  (hρ.exists_loopMult hab hbc).choose

/-- It is the composition of graphs. -/
theorem loopMult_loopι (hρ : IsSelfDual ρ) (hab : a ≤ b) (hbc : b ≤ c) :
    loopMult hρ hab hbc ≫ loopι ρ a c =
      SmoothSpace.prodMap (loopι ρ b c) (loopι ρ a b) ≫ graphMult ρ a b c :=
  (hρ.exists_loopMult hab hbc).choose_spec

omit [IsAlgClosed k] in
/-- The products of maps of the system are those of the spaces. -/
theorem tmap_eq_prodMap {P U Q W : SmoothSpace k} (f : P ⟶ U) (g : Q ⟶ W) :
    (smoothExternalSystem k).tmap f g = SmoothSpace.prodMap f g :=
  SmoothSpace.hom_ext ((prod.map_map _ _ _ _).trans
    (congrArg₂ prod.map (Category.comp_id _) (Category.id_comp _)))

/-- The inclusion of the component is a monomorphism of smooth spaces. -/
instance (a b : ℕ) : Mono (loopι ρ a b) where
  right_cancellation f g h := by
    have : Mono (loopι ρ a b).map := Over.mono_of_mono_left _
    exact SmoothSpace.hom_ext ((cancel_mono (loopι ρ a b).map).1 (congrArg SmoothSpace.Hom.map h))

/-- **The composition of graphs of loops is associative.** -/
theorem loopMult_assoc (hρ : IsSelfDual ρ) {e : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (hce : c ≤ e) :
    (smoothAssociatorSystem k).assocV (loopSpace ρ c e) (loopSpace ρ b c) (loopSpace ρ a b) ≫
        (smoothExternalSystem k).tmap (𝟙 _) (loopMult hρ hab hbc) ≫
          loopMult hρ (hab.trans hbc) hce =
      (smoothExternalSystem k).tmap (loopMult hρ hbc hce) (𝟙 _) ≫
        loopMult hρ hab (hbc.trans hce) := by
  have h {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) : loopMult hρ hab hbc ≫ loopι ρ a c =
      (smoothExternalSystem k).tmap (loopι ρ b c) (loopι ρ a b) ≫ graphMult ρ a b c :=
    (loopMult_loopι hρ hab hbc).trans (congrArg (· ≫ _) (tmap_eq_prodMap _ _).symm)
  refine (smoothAssociatorSystem k).assoc_of_mono (h hab hbc) (h (hab.trans hbc) hce) (h hbc hce)
    (h hab (hbc.trans hce)) ?_
  exact (congrArg (_ ≫ · ≫ _) (tmap_eq_prodMap _ _)).trans
    ((graphMult_assoc ρ a b c e _ (smoothAssociatorSystem_assocV _ _ _)).trans
      (congrArg (· ≫ _) (tmap_eq_prodMap _ _).symm))

end SatakeTheory

end
