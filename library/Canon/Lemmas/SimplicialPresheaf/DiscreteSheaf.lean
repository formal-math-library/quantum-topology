import Canon.Lemmas.SimplicialPresheaf.Discrete
import Canon.Lemmas.SimplicialPresheaf.Cotensor

/-!
# Descent for levelwise discrete simplicial presheaves

Let `Z₀` be a presheaf of sets and `j : Z ⟶ R` a levelwise weak equivalence from the levelwise
discrete `Z` to an injectively fibrant `R`. There is a map `q : R ⟶ Z` under `Z`. Let `E` have as
`n`-simplices the families, indexed by the operators out of `[n]`, of simplices of `R` in one
fibre of `q`. The map `R ⟶ E` is a levelwise monomorphism and weak equivalence, hence has a
retraction, and in `E` the homotopy from the identity to `q ≫ j` is given by case distinction.
So `R` and `Z` have homotopy equivalent mapping spaces (`weakEquivalences_mappingSpacePrecomp`),
and a levelwise discrete presheaf is an ∞-sheaf as soon as maps into it descend along every
Čech augmentation (`isInfinitySheaf_disc`).
-/

open CategoryTheory Limits MonoidalCategory Opposite Simplicial

noncomputable section

universe u

namespace SSet.KanHomotopy

open SSet

/-- A homotopy of maps, from its underlying map on the cylinder. -/
def homotopyOfMap {X Y : SSet.{u}} {f g : X ⟶ Y} (h : X ⊗ Δ[1] ⟶ Y) (h₀ : ι₀ ≫ h = f)
    (h₁ : ι₁ ≫ h = g) : SSet.Homotopy f g where
  h := h
  h₀ := h₀
  h₁ := h₁
  rel := by
    ext _ ⟨⟨_, hx⟩, _⟩
    exact hx.elim

/-- A homotopy followed by a map. -/
def homotopyPostcomp {X Y W : SSet.{u}} {f g : X ⟶ Y} (H : SSet.Homotopy f g) (k : Y ⟶ W) :
    SSet.Homotopy (f ≫ k) (g ≫ k) :=
  homotopyOfMap (H.h ≫ k) (by rw [SSet.Homotopy.h₀_assoc]) (by rw [SSet.Homotopy.h₁_assoc])

/-- A map homotopic to a weak equivalence is one. -/
theorem weakEquivalences_of_homotopic {X Y : SSet.{u}} {f g : X ⟶ Y} (H : SSet.Homotopy f g)
    (hg : SSet.weakEquivalences g) : SSet.weakEquivalences f := by
  intro W hW
  have : KanComplex W := hW
  refine ⟨fun a => ?_, fun h h' H' => (hg W hW).2 h h' ?_⟩
  · obtain ⟨h, Hh⟩ := (hg W hW).1 a
    exact ⟨h, homotopy_trans ⟨homotopyPostcomp H h⟩ Hh⟩
  · exact homotopy_trans (homotopy_trans (homotopy_symm ⟨homotopyPostcomp H h⟩) H')
      ⟨homotopyPostcomp H h'⟩

/-- If `a ≫ b` is the identity and `b ≫ a` is homotopic to the identity, then `b` is a weak
equivalence. -/
theorem weakEquivalences_of_homotopyInverse {P M : SSet.{u}} (a : P ⟶ M) (b : M ⟶ P)
    (hab : a ≫ b = 𝟙 P) (H : SSet.Homotopy (𝟙 M) (b ≫ a)) : SSet.weakEquivalences b := by
  intro W hW
  have : KanComplex W := hW
  refine ⟨fun g => ⟨a ≫ g, ?_⟩, fun k k' ⟨H'⟩ => ?_⟩
  · have h := homotopy_symm (Y := W) ⟨homotopyPostcomp H g⟩
    rwa [Category.id_comp, Category.assoc] at h
  · have h := homotopyPrecomp a H'
    rw [reassoc_of% hab, reassoc_of% hab] at h
    exact ⟨h⟩

end SSet.KanHomotopy

namespace CategoryTheory.DiscretePresheaf

open SSet.KanHomotopy SimplicialPresheaf

variable {J : Type u} [SmallCategory J] {Z₀ : J ⥤ Type u} {R : J ⥤ SSet.{u}}

/-- The levelwise discrete presheaf on a presheaf of sets. -/
abbrev discFunctor (Z₀ : J ⥤ Type u) : J ⥤ SSet.{u} :=
  Z₀ ⋙ Functor.const SimplexCategoryᵒᵖ

/-- A levelwise weak equivalence out of a levelwise discrete presheaf has a retraction. -/
theorem exists_retraction (j : discFunctor Z₀ ⟶ R) (hj : ∀ c, SSet.weakEquivalences (j.app c)) :
    ∃ q : R ⟶ discFunctor Z₀, j ≫ q = 𝟙 _ := by
  choose q hq using fun c => exists_comp_eq (hj c) (T := Z₀.obj c) (𝟙 (disc (Z₀.obj c)))
  refine ⟨{ app := q, naturality := fun c c' g => eq_of_comp_eq (hj c) (T := Z₀.obj c') ?_ },
    NatTrans.ext (funext hq)⟩
  rw [← Category.assoc, ← j.naturality, Category.assoc, hq c']
  refine (Category.comp_id _).trans ?_
  rw [← Category.assoc, hq c]
  exact (Category.id_comp _).symm

variable (q : R ⟶ discFunctor Z₀)

/-- The value of `q` at a simplex, as an element of `Z₀ c`. -/
abbrev val {c : J} {n : SimplexCategoryᵒᵖ} (x : (R.obj c).obj n) : Z₀.obj c :=
  (q.app c).app n x

/-- `val` is unchanged by simplicial operators. -/
theorem val_map {c : J} {n m : SimplexCategoryᵒᵖ} (θ : n ⟶ m) (x : (R.obj c).obj n) :
    val q ((R.obj c).map θ x) = val q x :=
  app_map (q.app c) θ x

/-- `val` is natural in the index category. -/
theorem val_natural {c c' : J} (g : c ⟶ c') {n : SimplexCategoryᵒᵖ} (x : (R.obj c).obj n) :
    val q ((R.map g).app n x) = Z₀.map g (val q x) :=
  congrArg (fun φ : R.obj c ⟶ disc (Z₀.obj c') => φ.app n x) (q.naturality g)

/-- An `n`-simplex of the fibrewise cofree replacement: a simplex of `R c` for every operator
out of `[n]`, all in one fibre of `q`. -/
abbrev FreeSimplex (c : J) (n : SimplexCategoryᵒᵖ) : Type u :=
  {φ : ∀ m, (n ⟶ m) → (R.obj c).obj m // ∀ m θ, val q (φ m θ) = val q (φ n (𝟙 n))}

/-- The fibrewise cofree replacement of `R` over `Z`. -/
def free : J ⥤ SSet.{u} where
  obj c :=
    { obj n := FreeSimplex q c n
      map f := ↾fun φ => ⟨fun m θ => φ.1 m (f ≫ θ), fun m θ =>
        (φ.2 m (f ≫ θ)).trans (φ.2 _ (f ≫ 𝟙 _)).symm⟩
      map_id n := ConcreteCategory.hom_ext _ _ fun φ =>
        Subtype.ext (funext fun m => funext fun θ => congrArg (φ.1 m) (Category.id_comp θ))
      map_comp f g := ConcreteCategory.hom_ext _ _ fun φ =>
        Subtype.ext (funext fun m => funext fun θ => congrArg (φ.1 m) (Category.assoc f g θ)) }
  map g :=
    { app n := ↾fun φ => ⟨fun m θ => (R.map g).app m (φ.1 m θ), fun m θ => by
        rw [val_natural, val_natural, φ.2 m θ]⟩
      naturality _ _ _ := rfl }
  map_id c := NatTrans.ext <| funext fun n => ConcreteCategory.hom_ext _ _ fun φ =>
    Subtype.ext <| funext fun m => funext fun θ => by
      change (R.map (𝟙 c)).app m (φ.1 m θ) = φ.1 m θ
      rw [R.map_id]; rfl
  map_comp g h := NatTrans.ext <| funext fun n => ConcreteCategory.hom_ext _ _ fun φ =>
    Subtype.ext <| funext fun m => funext fun θ => by
      change (R.map (g ≫ h)).app m (φ.1 m θ) = (R.map h).app m ((R.map g).app m (φ.1 m θ))
      rw [R.map_comp]; rfl

/-- The unit `R ⟶ free q`: a simplex goes to all its images under operators. -/
def freeUnit : R ⟶ free q where
  app c :=
    { app n := ↾fun x => ⟨fun m θ => (R.obj c).map θ x, fun m θ => by
        rw [val_map, val_map]⟩
      naturality n n' f := by
        ext x
        refine Subtype.ext (funext fun m => funext fun θ => ?_)
        exact (Functor.map_comp_apply (R.obj c) f θ x).symm }
  naturality c c' g := by
    ext n x
    refine Subtype.ext (funext fun m => funext fun θ => ?_)
    exact (NatTrans.naturality_apply (R.map g) θ x).symm

/-- The map `free q ⟶ Z` that reads the fibre. -/
def freeVal : free q ⟶ discFunctor Z₀ where
  app c :=
    { app n := ↾fun φ => val q (φ.1 n (𝟙 n))
      naturality n n' f := by ext φ; exact φ.2 _ _ }
  naturality c c' g := by ext n φ; exact val_natural q g _

/-- The unit followed by the fibre map is `q`. -/
theorem freeUnit_freeVal : freeUnit q ≫ freeVal q = q := by
  ext c n x
  exact val_map q (𝟙 n) x

/-- The unit is a monomorphism at every object. -/
theorem mono_freeUnit_app (c : J) : Mono ((freeUnit q).app c) := by
  have : ∀ n, Mono (((freeUnit q).app c).app n) := fun n => by
    rw [mono_iff_injective]
    intro x y h
    have h' := congrArg (fun φ : FreeSimplex q c n => φ.1 n (𝟙 n)) h
    change (R.obj c).map (𝟙 n) x = (R.obj c).map (𝟙 n) y at h'
    rwa [Functor.map_id_apply, Functor.map_id_apply] at h'
  exact NatTrans.mono_of_mono_app _

variable (j : discFunctor Z₀ ⟶ R) (hjq : j ≫ q = 𝟙 _)

include hjq in
/-- `val` of a value of `j` is its argument. -/
theorem val_section {c : J} (n : SimplexCategoryᵒᵖ) (z : Z₀.obj c) :
    val q ((j.app c).app n z) = z :=
  congrArg (fun φ : discFunctor Z₀ ⟶ discFunctor Z₀ => (φ.app c).app n z) hjq

/-- Whether a simplex of `Δ[1]` is the degenerate simplex at the vertex `0`. -/
def IsAtZero {n : SimplexCategoryᵒᵖ} (t : (Δ[1] : SSet.{u}).obj n) : Prop :=
  ∀ i, (SSet.stdSimplex.objEquiv t).toOrderHom i = 0

open scoped Classical in
/-- The contraction of `free q` onto the image of `j`: the given family at the end `0`, the
family of values of `j` elsewhere. -/
def freeContraction (c : J) : (free q).obj c ⊗ Δ[1] ⟶ (free q).obj c where
  app n := ↾fun p => ⟨fun m θ => if IsAtZero ((Δ[1] : SSet.{u}).map θ p.2) then p.1.1 m θ
      else (j.app c).app m (val q (p.1.1 n (𝟙 n))), fun m θ => by
    have h : ∀ k (η : n ⟶ k), val q (if IsAtZero ((Δ[1] : SSet.{u}).map η p.2) then p.1.1 k η
        else (j.app c).app k (val q (p.1.1 n (𝟙 n)))) = val q (p.1.1 n (𝟙 n)) := fun k η => by
      split
      · exact p.1.2 k η
      · exact val_section q j hjq k _
    rw [h, h]⟩
  naturality n n' f := by
    ext ⟨φ, t⟩
    refine Subtype.ext (funext fun m => funext fun θ => ?_)
    change (if IsAtZero ((Δ[1] : SSet.{u}).map θ ((Δ[1] : SSet.{u}).map f t)) then _
        else (j.app c).app m (val q (φ.1 n' (f ≫ 𝟙 n')))) =
      if IsAtZero ((Δ[1] : SSet.{u}).map (f ≫ θ) t) then φ.1 m (f ≫ θ)
        else (j.app c).app m (val q (φ.1 n (𝟙 n)))
    rw [← Functor.map_comp_apply, φ.2 _ (f ≫ 𝟙 n')]
    rfl

/-- The contraction is natural in the index category. -/
theorem freeContraction_natural {c c' : J} (g : c ⟶ c') :
    (free q).map g ▷ Δ[1] ≫ freeContraction q j hjq c' =
      freeContraction q j hjq c ≫ (free q).map g := by
  classical
  ext n ⟨φ, t⟩
  refine Subtype.ext (funext fun m => funext fun θ => ?_)
  change (if IsAtZero ((Δ[1] : SSet.{u}).map θ t) then (R.map g).app m (φ.1 m θ)
      else (j.app c').app m (val q ((R.map g).app n (φ.1 n (𝟙 n))))) =
    (R.map g).app m (if IsAtZero ((Δ[1] : SSet.{u}).map θ t) then φ.1 m θ
      else (j.app c).app m (val q (φ.1 n (𝟙 n))))
  rw [val_natural]
  split
  · rfl
  exact congrArg (fun ψ : disc (Z₀.obj c) ⟶ R.obj c' => ψ.app m (val q (φ.1 n (𝟙 n))))
    (j.naturality g)

/-- At the end `0` the contraction is the identity. -/
theorem ι₀_freeContraction (c : J) : SSet.ι₀ ≫ freeContraction q j hjq c = 𝟙 _ := by
  classical
  ext n φ
  exact Subtype.ext (funext fun m => funext fun θ => if_pos fun _ => rfl)

/-- At the end `1` the contraction is the fibre map followed by `j`. -/
theorem ι₁_freeContraction (c : J) : SSet.ι₁ ≫ freeContraction q j hjq c =
    (freeVal q).app c ≫ j.app c ≫ (freeUnit q).app c := by
  classical
  ext n φ
  refine Subtype.ext (funext fun m => funext fun θ => ?_)
  refine (if_neg fun h => absurd (h 0) (show ¬ ((1 : Fin 2) = 0) by decide)).trans ?_
  exact (NatTrans.naturality_apply (j.app c) θ _)

include hjq in
/-- The fibre map of the replacement is a levelwise weak equivalence. -/
theorem weakEquivalences_freeVal (c : J) : SSet.weakEquivalences ((freeVal q).app c) :=
  weakEquivalences_of_homotopyInverse (j.app c ≫ (freeUnit q).app c) _
    (by rw [Category.assoc, ← NatTrans.comp_app, freeUnit_freeVal, ← NatTrans.comp_app, hjq]; rfl)
    (homotopyOfMap (freeContraction q j hjq c) (ι₀_freeContraction q j hjq c)
      (ι₁_freeContraction q j hjq c))

include hjq in
/-- A levelwise weak equivalence `j` from a levelwise discrete presheaf to an injectively fibrant
one has, with its retraction `q`, a natural homotopy from the identity to `q ≫ j`. -/
theorem exists_natural_homotopy (hj : ∀ c, SSet.weakEquivalences (j.app c))
    (hR : injectiveFibrations J (terminal.from R)) :
    ∃ h : ∀ c, R.obj c ⊗ Δ[1] ⟶ R.obj c,
      (∀ ⦃c c' : J⦄ (g : c ⟶ c'), R.map g ▷ Δ[1] ≫ h c' = h c ≫ R.map g) ∧
        (∀ c, SSet.ι₀ ≫ h c = 𝟙 _) ∧ ∀ c, SSet.ι₁ ≫ h c = q.app c ≫ j.app c := by
  have hq : ∀ c, SSet.weakEquivalences (q.app c) := fun c =>
    weakEquivalences_of_retraction (j.app c) _ (by rw [← NatTrans.comp_app, hjq]; rfl) (hj c)
  have hu : ∀ c, SSet.weakEquivalences ((freeUnit q).app c) := fun c => by
    have hv := weakEquivalences_freeVal q j hjq c
    have hs : (j.app c ≫ (freeUnit q).app c) ≫ (freeVal q).app c = 𝟙 _ := by
      rw [Category.assoc, ← NatTrans.comp_app, freeUnit_freeVal, ← NatTrans.comp_app, hjq]; rfl
    have hw := weakEquivalences_comp (hq c)
      (weakEquivalences_of_section _ _ hs hv)
    -- `freeUnit` is homotopic to `q ≫ j ≫ freeUnit`
    refine weakEquivalences_of_homotopic
      (homotopyOfMap ((freeUnit q).app c ▷ Δ[1] ≫ freeContraction q j hjq c) ?_ ?_) hw
    · rw [SSet.ι₀_comp_assoc, ι₀_freeContraction, Category.comp_id]
    · rw [SSet.ι₁_comp_assoc, ι₁_freeContraction, ← Category.assoc, ← NatTrans.comp_app,
        freeUnit_freeVal]
  have := hR (freeUnit q) ⟨mono_freeUnit_app q, hu⟩
  have sq : CommSq (𝟙 R) (freeUnit q) (terminal.from R) (terminal.from _) :=
    ⟨terminal.hom_ext _ _⟩
  refine ⟨fun c => (freeUnit q).app c ▷ Δ[1] ≫ freeContraction q j hjq c ≫ sq.lift.app c,
    fun c c' g => ?_, fun c => ?_, fun c => ?_⟩
  · rw [← comp_whiskerRight_assoc, (freeUnit q).naturality, comp_whiskerRight_assoc,
      reassoc_of% freeContraction_natural q j hjq g, Category.assoc, Category.assoc,
      sq.lift.naturality]
  · rw [SSet.ι₀_comp_assoc, reassoc_of% ι₀_freeContraction q j hjq c, ← NatTrans.comp_app,
      sq.fac_left]
    rfl
  · rw [SSet.ι₁_comp_assoc, reassoc_of% ι₁_freeContraction q j hjq c, ← NatTrans.comp_app,
      sq.fac_left, NatTrans.id_app, Category.comp_id, ← Category.assoc, ← NatTrans.comp_app,
      freeUnit_freeVal]

section MappingSpace

variable {A B Z : J ⥤ SSet.{u}}

/-- The component at `c` of a simplex of a mapping space, evaluated. -/
abbrev ev {n : SimplexCategoryᵒᵖ} (g : (mappingSpace A R).obj n) (c : J)
    {m : SimplexCategoryᵒᵖ} (θ : n ⟶ m) (a : (A.obj c).obj m) : (R.obj c).obj m :=
  ((Enriched.FunctorCategory.enrichedHomπ SSet.{u} A R c).app n g).app m θ a

/-- Postcomposition of mapping spaces with a map of simplicial presheaves. -/
def mappingSpacePostcomp (A : J ⥤ SSet.{u}) (f : R ⟶ Z) :
    mappingSpace A R ⟶ mappingSpace A Z :=
  end_.lift (fun c => Enriched.FunctorCategory.enrichedHomπ SSet.{u} A R c ≫
    eHomWhiskerLeft SSet.{u} (A.obj c) (f.app c)) fun i c g => by
      change (_ ≫ _) ≫ eHomWhiskerLeft SSet.{u} (A.obj i) (Z.map g) =
        (_ ≫ _) ≫ eHomWhiskerRight SSet.{u} (A.map g) (Z.obj c)
      rw [Category.assoc, Category.assoc, ← eHomWhiskerLeft_comp, ← f.naturality,
        eHomWhiskerLeft_comp, eHom_whisker_exchange, ← Category.assoc, ← Category.assoc,
        Enriched.FunctorCategory.enrichedHom_condition]

/-- Postcomposition at a component. -/
theorem mappingSpacePostcomp_π (f : R ⟶ Z) (c : J) : mappingSpacePostcomp A f ≫
    Enriched.FunctorCategory.enrichedHomπ SSet.{u} A Z c =
      Enriched.FunctorCategory.enrichedHomπ SSet.{u} A R c ≫
        eHomWhiskerLeft SSet.{u} (A.obj c) (f.app c) :=
  end_.lift_π _ _ c

/-- Precomposition and postcomposition commute. -/
theorem mappingSpacePrecomp_postcomp (s : A ⟶ B) (f : R ⟶ Z) :
    mappingSpacePrecomp s R ≫ mappingSpacePostcomp A f =
      mappingSpacePostcomp B f ≫ mappingSpacePrecomp s Z := by
  refine end_.hom_ext fun c => ?_
  change (_ ≫ _) ≫ Enriched.FunctorCategory.enrichedHomπ SSet.{u} A Z c =
    (_ ≫ _) ≫ Enriched.FunctorCategory.enrichedHomπ SSet.{u} A Z c
  rw [Category.assoc, mappingSpacePostcomp_π, ← Category.assoc,
    SSet.MappingSpace.mappingSpacePrecomp_π, Category.assoc, ← eHom_whisker_exchange,
    Category.assoc, SSet.MappingSpace.mappingSpacePrecomp_π,
    reassoc_of% mappingSpacePostcomp_π (A := B) f c]

/-- Postcomposition with a split monomorphism and then with its retraction is the identity. -/
theorem mappingSpacePostcomp_comp (A : J ⥤ SSet.{u}) (q : R ⟶ Z) (j : Z ⟶ R) (h : j ≫ q = 𝟙 Z) :
    mappingSpacePostcomp A j ≫ mappingSpacePostcomp A q = 𝟙 _ := by
  refine end_.hom_ext fun c => ?_
  have e : eHomWhiskerLeft SSet.{u} (A.obj c) (j.app c) ≫
      eHomWhiskerLeft SSet.{u} (A.obj c) (q.app c) = 𝟙 _ := by
    rw [← eHomWhiskerLeft_comp, ← NatTrans.comp_app, h, NatTrans.id_app, eHomWhiskerLeft_id]
  change (_ ≫ _) ≫ Enriched.FunctorCategory.enrichedHomπ SSet.{u} A Z c = _
  rw [Category.assoc, mappingSpacePostcomp_π, reassoc_of% mappingSpacePostcomp_π (A := A) j c, e]
  exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- The component at `c` of `mappingSpaceCylinder`. -/
def mappingSpaceCylinderApp (A : J ⥤ SSet.{u}) {c : J} (h : R.obj c ⊗ Δ[1] ⟶ R.obj c) :
    mappingSpace A R ⊗ Δ[1] ⟶ EnrichedCategory.Hom (V := SSet.{u}) (A.obj c) (R.obj c) where
  app := fun n => ↾fun p => ⟨fun m θ => ↾fun a =>
     h.app m (ev p.1 c θ a, (Δ[1] : SSet.{u}).map θ p.2), fun {m m'} f θ => by
   ext a
   change h.app m' (ev p.1 c (θ ≫ f) ((A.obj c).map f a),
       (Δ[1] : SSet.{u}).map (θ ≫ f) p.2) = (R.obj c).map f _
   refine Eq.trans (congrArg (h.app m') (Prod.ext ?_ ?_))
     (NatTrans.naturality_apply h f
       ((ev p.1 c θ a, (Δ[1] : SSet.{u}).map θ p.2) : (R.obj c ⊗ Δ[1]).obj m))
   · exact ConcreteCategory.congr_hom
       (((Enriched.FunctorCategory.enrichedHomπ SSet.{u} A R c).app n p.1).naturality f θ) a
   · exact Functor.map_comp_apply (Δ[1] : SSet.{u}) θ f p.2⟩
  naturality := fun n n' f => by
   ext ⟨g, t⟩
   apply Functor.functorHom_ext
   intro m θ
   ext a
   refine congrArg (h.app m) (Prod.ext ?_ ?_)
   · exact congrArg (fun ψ => ψ.app m θ a)
       (NatTrans.naturality_apply (Enriched.FunctorCategory.enrichedHomπ SSet.{u} A R c) f g)
   · exact (Functor.map_comp_apply (Δ[1] : SSet.{u}) f θ t).symm

/-- A natural family of cylinders `R c ⊗ Δ[1] ⟶ R c` acts on mapping spaces. -/
def mappingSpaceCylinder (A : J ⥤ SSet.{u}) (h : ∀ c, R.obj c ⊗ Δ[1] ⟶ R.obj c)
    (hn : ∀ ⦃c c' : J⦄ (g : c ⟶ c'), R.map g ▷ Δ[1] ≫ h c' = h c ≫ R.map g) :
    mappingSpace A R ⊗ Δ[1] ⟶ mappingSpace A R :=
  end_.lift (fun c => mappingSpaceCylinderApp A (h c))
    fun i c g => by
      ext n ⟨x, t⟩
      apply Functor.functorHom_ext
      intro m θ
      ext a
      change (R.map g).app m ((h i).app m (ev x i θ a, (Δ[1] : SSet.{u}).map θ t)) =
        (h c).app m (ev x c θ ((A.map g).app m a), (Δ[1] : SSet.{u}).map θ t)
      have hx := congrArg
        (fun ψ : mappingSpace A R ⟶ EnrichedCategory.Hom (V := SSet.{u}) (A.obj i) (R.obj c) =>
          (ψ.app n x).app m θ a)
        (Enriched.FunctorCategory.enrichedHom_condition SSet.{u} A R g)
      have hh := ConcreteCategory.congr_hom (NatTrans.congr_app (hn g) m)
        ((ev x i θ a, (Δ[1] : SSet.{u}).map θ t) : (R.obj i ⊗ Δ[1]).obj m)
      refine hh.symm.trans (congrArg ((h c).app m) (Prod.ext ?_ rfl))
      exact hx

/-- The cylinder at a component. -/
theorem mappingSpaceCylinder_π (A : J ⥤ SSet.{u}) (h : ∀ c, R.obj c ⊗ Δ[1] ⟶ R.obj c)
    (hn : ∀ ⦃c c' : J⦄ (g : c ⟶ c'), R.map g ▷ Δ[1] ≫ h c' = h c ≫ R.map g) (c : J) :
    mappingSpaceCylinder A h hn ≫ Enriched.FunctorCategory.enrichedHomπ SSet.{u} A R c =
      mappingSpaceCylinderApp A (h c) :=
  end_.lift_π _ _ c

include hjq in
/-- Postcomposition with the retraction is a weak equivalence of mapping spaces. -/
theorem weakEquivalences_mappingSpacePostcomp (hj : ∀ c, SSet.weakEquivalences (j.app c))
    (hR : injectiveFibrations J (terminal.from R)) (A : J ⥤ SSet.{u}) :
    SSet.weakEquivalences (mappingSpacePostcomp A q) ∧
      Nonempty (SSet.Homotopy (𝟙 (mappingSpace A R))
        (mappingSpacePostcomp A q ≫ mappingSpacePostcomp A j)) := by
  obtain ⟨h, hn, h₀, h₁⟩ := exists_natural_homotopy q j hjq hj hR
  have H : SSet.Homotopy (𝟙 (mappingSpace A R))
      (mappingSpacePostcomp A q ≫ mappingSpacePostcomp A j) := by
    refine homotopyOfMap (mappingSpaceCylinder A h hn) ?_ ?_
    · refine end_.hom_ext fun c => ?_
      change (_ ≫ _) ≫ Enriched.FunctorCategory.enrichedHomπ SSet.{u} A R c =
        𝟙 _ ≫ Enriched.FunctorCategory.enrichedHomπ SSet.{u} A R c
      rw [Category.assoc, mappingSpaceCylinder_π, Category.id_comp]
      ext n g
      apply Functor.functorHom_ext
      intro m θ
      ext a
      exact ConcreteCategory.congr_hom (NatTrans.congr_app (h₀ c) m) (ev g c θ a)
    · refine end_.hom_ext fun c => ?_
      change (_ ≫ _) ≫ Enriched.FunctorCategory.enrichedHomπ SSet.{u} A R c =
        (_ ≫ _) ≫ Enriched.FunctorCategory.enrichedHomπ SSet.{u} A R c
      rw [Category.assoc, mappingSpaceCylinder_π, Category.assoc,
        mappingSpacePostcomp_π, reassoc_of% mappingSpacePostcomp_π (A := A) q c,
        ← eHomWhiskerLeft_comp]
      ext n g
      apply Functor.functorHom_ext
      intro m θ
      ext a
      exact ConcreteCategory.congr_hom (NatTrans.congr_app (h₁ c) m) (ev g c θ a)
  exact ⟨weakEquivalences_of_homotopyInverse (mappingSpacePostcomp A j) _
    (mappingSpacePostcomp_comp A q j hjq) H, ⟨H⟩⟩

/-- Let `j` be a levelwise weak equivalence from a levelwise discrete presheaf to an injectively
fibrant `R`. If composition with `s` is a bijection on maps into the discrete presheaf, then
`Map(s, R)` is a weak equivalence. -/
theorem weakEquivalences_mappingSpacePrecomp (j : discFunctor Z₀ ⟶ R)
    (hj : ∀ c, SSet.weakEquivalences (j.app c)) (hR : injectiveFibrations J (terminal.from R))
    (s : A ⟶ B) (hs : Function.Bijective fun φ : B ⟶ discFunctor Z₀ => s ≫ φ) :
    SSet.weakEquivalences (mappingSpacePrecomp s R) := by
  obtain ⟨q, hjq⟩ := exists_retraction j hj
  obtain ⟨hA, ⟨H⟩⟩ := weakEquivalences_mappingSpacePostcomp q j hjq hj hR A
  obtain ⟨hB, -⟩ := weakEquivalences_mappingSpacePostcomp q j hjq hj hR B
  have hsec : SSet.weakEquivalences (mappingSpacePostcomp A j) :=
    SSet.KanHomotopy.weakEquivalences_of_section _ (mappingSpacePostcomp A q)
      (mappingSpacePostcomp_comp A q j hjq) hA
  have hZ := (weakEquivalences_mappingSpacePrecomp_iff s Z₀).2 hs
  refine weakEquivalences_of_homotopic (g := mappingSpacePostcomp B q ≫
    mappingSpacePrecomp s (discFunctor Z₀) ≫ mappingSpacePostcomp A j) ?_
    (SSet.KanHomotopy.weakEquivalences_comp hB
      (SSet.KanHomotopy.weakEquivalences_comp hZ hsec))
  have H' := homotopyPrecomp (mappingSpacePrecomp s R) H
  rwa [Category.comp_id, ← Category.assoc, mappingSpacePrecomp_postcomp, Category.assoc] at H'

end MappingSpace

/-- A levelwise discrete simplicial presheaf is an ∞-sheaf as soon as composition with the Čech
augmentation of every covering family is a bijection on maps into it. -/
theorem isInfinitySheaf_disc {C : Type u} [SmallCategory C] (K : Precoverage C)
    (Z₀ : Cᵒᵖ ⥤ Type u)
    (h : ∀ (V : C), ∀ S ∈ K.coverings V, Function.Bijective fun φ :
      ((Functor.const SimplexCategoryᵒᵖ).obj (yoneda.obj V)).flip ⟶ discFunctor Z₀ =>
        Presheaf.cechNerveAugmentation (fun i : S.uncurry => i.1.2) ≫ φ) :
    IsInfinitySheaf K (discFunctor Z₀) :=
  fun _ j hj hR V S hS => weakEquivalences_mappingSpacePrecomp j hj hR _ (h V S hS)

end CategoryTheory.DiscretePresheaf

end
