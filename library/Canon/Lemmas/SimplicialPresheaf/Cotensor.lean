import Canon.Lemmas.SSet.CodiscreteMaps
import Canon.Lemmas.SSet.KanHomotopy

/-!
# Maps into the mapping space of simplicial presheaves

For simplicial presheaves `A Z : J ⥤ SSet` and a simplicial set `X`, the maps `X ⟶ Map(A, Z)`
into the strict mapping space are the maps `A ⟶ Z^X` into the cotensor `j ↦ Hom(X, Z j)`
(`curryEquiv`), naturally in `A` (`curryEquiv_precomp`). Hence `Map(s, Z)` is an isomorphism
as soon as composition with `s` is a bijection on maps into every cotensor `Z^X`
(`isIso_mappingSpacePrecomp_of_bijective`). For the levelwise discrete representable presheaf
`Y_n` the maps `Y_n ⟶ Z^X` are the maps `X ⟶ Z n` (`cotensorYonedaEquiv`).
-/

open CategoryTheory Limits MonoidalCategory Opposite Simplicial

noncomputable section

universe u

namespace SSet.MappingSpace

open SimplicialPresheaf

/-- Exchanging the two variables of a family of maps `X_c × K_c → L_c`. -/
def swapHomObj {K L X : SSet.{u}} (φ : Functor.HomObj K L X) : Functor.HomObj X L K where
  app c k := ↾fun x => φ.app c x k
  naturality {c d} f k := by
    ext x
    exact ConcreteCategory.congr_hom (φ.naturality f x) k

/-- Maps `X ⟶ Hom(K, L)` are maps `K ⟶ Hom(X, L)`: both are families `X_c × K_c → L_c`. -/
def flipEquiv (K L X : SSet.{u}) : (X ⟶ K.functorHom L) ≃ (K ⟶ X.functorHom L) :=
  (Functor.functorHomEquiv K L X).trans
    ((Equiv.mk swapHomObj swapHomObj (fun _ => rfl) (fun _ => rfl)).trans
      (Functor.functorHomEquiv X L K).symm)

/-- The equivalence `flipEquiv` is natural in `L`: composition with `g : L ⟶ L'` on one side
corresponds to composition with `g` on the other. -/
theorem flipEquiv_comp_eHomWhiskerLeft {K L L' X : SSet.{u}} (m : X ⟶ K.functorHom L)
    (g : L ⟶ L') :
    flipEquiv K L' X (m ≫ eHomWhiskerLeft SSet.{u} K g) =
      flipEquiv K L X m ≫ eHomWhiskerLeft SSet.{u} X g := by
  ext c k d f x
  rfl

/-- The equivalence `flipEquiv` is natural in `K`: restriction along `f : K' ⟶ K` corresponds to
precomposition with `f`. -/
theorem flipEquiv_comp_eHomWhiskerRight {K K' L X : SSet.{u}} (m : X ⟶ K.functorHom L)
    (f : K' ⟶ K) :
    flipEquiv K' L X (m ≫ eHomWhiskerRight SSet.{u} f L) = f ≫ flipEquiv K L X m := by
  ext c k d φ x
  exact congrArg ((m.app d x).app d (𝟙 d)) (ConcreteCategory.congr_hom (f.naturality φ) k)

variable {J : Type u} [SmallCategory J]

/-- The cotensor `Z^X` of a simplicial presheaf by a simplicial set: `j ↦ Hom(X, Z j)`. -/
abbrev cotensor (X : SSet.{u}) (Z : J ⥤ SSet.{u}) : J ⥤ SSet.{u} where
  obj j := X.functorHom (Z.obj j)
  map g := eHomWhiskerLeft SSet.{u} X (Z.map g)
  map_id j := by rw [Z.map_id]; exact eHomWhiskerLeft_id SSet.{u} X (Z.obj j)
  map_comp f g := by rw [Z.map_comp]; exact eHomWhiskerLeft_comp SSet.{u} X (Z.map f) (Z.map g)

/-- A map `X ⟶ Map(A, Z)` as a map `A ⟶ Z^X`. -/
def curry {X : SSet.{u}} {A Z : J ⥤ SSet.{u}} (m : X ⟶ mappingSpace A Z) : A ⟶ cotensor X Z where
  app j := flipEquiv _ _ X (m ≫ Enriched.FunctorCategory.enrichedHomπ SSet.{u} A Z j)
  naturality i j g := by
    change A.map g ≫ flipEquiv _ _ X _ = flipEquiv _ _ X _ ≫ eHomWhiskerLeft SSet.{u} X (Z.map g)
    rw [← flipEquiv_comp_eHomWhiskerRight, ← flipEquiv_comp_eHomWhiskerLeft, Category.assoc,
      Category.assoc, Enriched.FunctorCategory.enrichedHom_condition]

/-- A map `A ⟶ Z^X` as a map `X ⟶ Map(A, Z)`. -/
def uncurry {X : SSet.{u}} {A Z : J ⥤ SSet.{u}} (ψ : A ⟶ cotensor X Z) : X ⟶ mappingSpace A Z :=
  end_.lift (fun j => (flipEquiv (A.obj j) (Z.obj j) X).symm (ψ.app j)) (fun i j g => by
    apply (flipEquiv (A.obj i) (Z.obj j) X).injective
    change flipEquiv _ _ X (_ ≫ eHomWhiskerLeft SSet.{u} (A.obj i) (Z.map g)) =
      flipEquiv _ _ X (_ ≫ eHomWhiskerRight SSet.{u} (A.map g) (Z.obj j))
    rw [flipEquiv_comp_eHomWhiskerLeft, flipEquiv_comp_eHomWhiskerRight, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply]
    exact (ψ.naturality g).symm)

/-- The projection at `j` of `uncurry ψ`. -/
theorem uncurry_π {X : SSet.{u}} {A Z : J ⥤ SSet.{u}} (ψ : A ⟶ cotensor X Z) (j : J) :
    uncurry ψ ≫ Enriched.FunctorCategory.enrichedHomπ SSet.{u} A Z j =
      (flipEquiv (A.obj j) (Z.obj j) X).symm (ψ.app j) :=
  end_.lift_π _ _ j

/-- Maps `X ⟶ Map(A, Z)` into the mapping space are maps `A ⟶ Z^X` into the cotensor. -/
def curryEquiv (X : SSet.{u}) (A Z : J ⥤ SSet.{u}) :
    (X ⟶ mappingSpace A Z) ≃ (A ⟶ cotensor X Z) where
  toFun := curry
  invFun := uncurry
  left_inv m := end_.hom_ext fun j =>
    (uncurry_π (curry m) j).trans ((flipEquiv (A.obj j) (Z.obj j) X).symm_apply_apply _)
  right_inv ψ := by
    ext j : 2
    exact (congrArg (flipEquiv (A.obj j) (Z.obj j) X) (uncurry_π ψ j)).trans
      ((flipEquiv (A.obj j) (Z.obj j) X).apply_symm_apply _)

/-- `Map(s, Z)` followed by the projection at `j` is the projection followed by restriction along
`s j`. -/
theorem mappingSpacePrecomp_π {A B : J ⥤ SSet.{u}} (s : A ⟶ B) (Z : J ⥤ SSet.{u}) (j : J) :
    mappingSpacePrecomp s Z ≫ Enriched.FunctorCategory.enrichedHomπ SSet.{u} A Z j =
      Enriched.FunctorCategory.enrichedHomπ SSet.{u} B Z j ≫
        eHomWhiskerRight SSet.{u} (s.app j) (Z.obj j) := by
  have h1 : Enriched.FunctorCategory.enrichedComp SSet.{u} A B Z ≫
      Enriched.FunctorCategory.enrichedHomπ SSet.{u} A Z j =
      (Enriched.FunctorCategory.enrichedHomπ SSet.{u} A B j ⊗ₘ
        Enriched.FunctorCategory.enrichedHomπ SSet.{u} B Z j) ≫
        eComp SSet.{u} (A.obj j) (B.obj j) (Z.obj j) :=
    Enriched.FunctorCategory.enrichedComp_π SSet.{u} A B Z j
  have h2 := Enriched.FunctorCategory.homEquiv_apply_π SSet.{u} s j
  rw [mappingSpacePrecomp, Category.assoc, Category.assoc, h1, tensorHom_def, Category.assoc,
    ← comp_whiskerRight_assoc, h2, ← whisker_exchange_assoc, eHomWhiskerRight,
    ← leftUnitor_inv_naturality_assoc]

/-- Under `curryEquiv`, composition with `Map(s, Z)` is composition with `s`. -/
theorem curryEquiv_precomp {X : SSet.{u}} {A B : J ⥤ SSet.{u}} (s : A ⟶ B) (Z : J ⥤ SSet.{u})
    (m : X ⟶ mappingSpace B Z) :
    curryEquiv X A Z (m ≫ mappingSpacePrecomp s Z) = s ≫ curryEquiv X B Z m := by
  ext j : 2
  change flipEquiv _ _ X ((m ≫ mappingSpacePrecomp s Z) ≫ _) = s.app j ≫ flipEquiv _ _ X _
  rw [Category.assoc, mappingSpacePrecomp_π, ← flipEquiv_comp_eHomWhiskerRight, Category.assoc]

/-- `Map(s, Z)` is an isomorphism as soon as composition with `s` is a bijection on the maps
into every cotensor `Z^X`. -/
theorem isIso_mappingSpacePrecomp_of_bijective {A B : J ⥤ SSet.{u}} (s : A ⟶ B)
    (Z : J ⥤ SSet.{u})
    (h : ∀ X : SSet.{u}, Function.Bijective fun ψ : B ⟶ cotensor X Z => s ≫ ψ) :
    IsIso (mappingSpacePrecomp s Z) := by
  rw [isIso_iff_yoneda_map_bijective]
  intro X
  have e : (fun m : X ⟶ mappingSpace B Z => m ≫ mappingSpacePrecomp s Z) =
      (curryEquiv X A Z).symm ∘ (fun ψ : B ⟶ cotensor X Z => s ≫ ψ) ∘ curryEquiv X B Z := by
    funext m
    exact ((curryEquiv X A Z).symm_apply_eq.2 (curryEquiv_precomp s Z m).symm).symm
  rw [e]
  exact (curryEquiv X A Z).symm.bijective.comp ((h X).comp (curryEquiv X B Z).bijective)

/-- The levelwise discrete representable presheaf `Y_n : j ↦ (n ⟶ j)`. -/
abbrev discreteCoyoneda (n : J) : J ⥤ SSet.{u} :=
  coyoneda.obj (op n) ⋙ Functor.const SimplexCategoryᵒᵖ

/-- The map `Y_n' ⟶ Y_n` of a map `f : n ⟶ n'`. -/
abbrev discreteCoyonedaMap {n n' : J} (f : n ⟶ n') : discreteCoyoneda n' ⟶ discreteCoyoneda n :=
  Functor.whiskerRight (coyoneda.map f.op) (Functor.const SimplexCategoryᵒᵖ)

/-- The Yoneda lemma for cotensors: a map `Y_n ⟶ Z^X` is a map `X ⟶ Z n`, its value at the
identity of `n`. -/
def cotensorYonedaEquiv (n : J) (X : SSet.{u}) (Z : J ⥤ SSet.{u}) :
    (discreteCoyoneda n ⟶ cotensor X Z) ≃ (X ⟶ Z.obj n) where
  toFun ψ :=
    { app c := ((ψ.app n).app c (𝟙 n)).app c (𝟙 c)
      naturality c d f := by
        have h1 := ((ψ.app n).app c (𝟙 n)).naturality f (𝟙 c)
        have h2 := Functor.HomObj.congr_app
          (ConcreteCategory.congr_hom ((ψ.app n).naturality f) (𝟙 n)) d (𝟙 d)
        refine (congrArg (X.map f ≫ ·) (h2.trans ?_)).trans h1
        exact congrArg (((ψ.app n).app c (𝟙 n)).app d)
          ((Category.comp_id f).trans (Category.id_comp f).symm) }
  invFun v :=
    { app j := (Functor.functorHomEquiv X (Z.obj j) _).symm
        { app c (f : n ⟶ j) := v.app c ≫ (Z.map f).app c
          naturality {c d} φ f := by
            change X.map φ ≫ v.app d ≫ (Z.map f).app d = _
            rw [v.naturality_assoc, (Z.map f).naturality, Category.assoc] }
      naturality j j' g := by
        ext c f d φ x
        change (Z.map (f ≫ g)).app d (v.app d x) = (Z.map g).app d ((Z.map f).app d (v.app d x))
        rw [Z.map_comp]
        rfl }
  left_inv ψ := by
    ext j c f d φ x
    have ha := Functor.HomObj.congr_app
      (ConcreteCategory.congr_hom (NatTrans.congr_app (ψ.naturality f) c) (𝟙 n)) d φ
    have hb := Functor.HomObj.congr_app
      (ConcreteCategory.congr_hom ((ψ.app n).naturality φ) (𝟙 n)) d (𝟙 d)
    change ((ψ.app j).app c (𝟙 n ≫ f)).app d φ =
      ((ψ.app n).app c (𝟙 n)).app d φ ≫ (Z.map f).app d at ha
    change ((ψ.app n).app d (𝟙 n)).app d (𝟙 d) = ((ψ.app n).app c (𝟙 n)).app d (φ ≫ 𝟙 d) at hb
    rw [Category.id_comp] at ha
    rw [Category.comp_id] at hb
    change (Z.map f).app d (((ψ.app n).app d (𝟙 n)).app d (𝟙 d) x) = ((ψ.app j).app c f).app d φ x
    rw [ha, hb]
    rfl
  right_inv v := by
    ext c x
    change (Z.map (𝟙 n)).app c (v.app c x) = v.app c x
    rw [Z.map_id]
    rfl

/-- The Yoneda lemma for cotensors is natural: restricting along `Y_n' ⟶ Y_n` is composing with
`Z n ⟶ Z n'`. -/
theorem cotensorYonedaEquiv_map {n n' : J} (f : n ⟶ n') (X : SSet.{u}) (Z : J ⥤ SSet.{u})
    (ψ : discreteCoyoneda n ⟶ cotensor X Z) :
    cotensorYonedaEquiv n' X Z (discreteCoyonedaMap f ≫ ψ) =
      cotensorYonedaEquiv n X Z ψ ≫ Z.map f := by
  ext c x
  have ha := Functor.HomObj.congr_app
    (ConcreteCategory.congr_hom (NatTrans.congr_app (ψ.naturality f) c) (𝟙 n)) c (𝟙 c)
  change ((ψ.app n').app c (𝟙 n ≫ f)).app c (𝟙 c) =
    ((ψ.app n).app c (𝟙 n)).app c (𝟙 c) ≫ (Z.map f).app c at ha
  change ((ψ.app n').app c (f ≫ 𝟙 n')).app c (𝟙 c) x =
    (Z.map f).app c (((ψ.app n).app c (𝟙 n)).app c (𝟙 c) x)
  rw [Category.id_comp] at ha
  rw [Category.comp_id, ha]
  rfl

/-- The cotensor is contravariant in the simplicial set. -/
def cotensorMap {X X' : SSet.{u}} (u : X' ⟶ X) (Z : J ⥤ SSet.{u}) :
    cotensor X Z ⟶ cotensor X' Z where
  app j := eHomWhiskerRight SSet.{u} u (Z.obj j)
  naturality i j g := by
    ext c a d f x
    rfl

/-- `curryEquiv` is natural in the simplicial set. -/
theorem curryEquiv_comp {X X' : SSet.{u}} (u : X' ⟶ X) {A Z : J ⥤ SSet.{u}}
    (m : X ⟶ mappingSpace A Z) :
    curryEquiv X' A Z (u ≫ m) = curryEquiv X A Z m ≫ cotensorMap u Z := by
  ext j c a d f x
  rfl

/-- The Yoneda lemma for cotensors is natural in the simplicial set. -/
theorem cotensorYonedaEquiv_comp {X X' : SSet.{u}} (u : X' ⟶ X) (n : J) (Z : J ⥤ SSet.{u})
    (ψ : discreteCoyoneda n ⟶ cotensor X Z) :
    cotensorYonedaEquiv n X' Z (ψ ≫ cotensorMap u Z) = u ≫ cotensorYonedaEquiv n X Z ψ := by
  ext c x
  rfl

/-- Evaluation at the identity of `n`: the map `Map(Y_n, Z) ⟶ Z n` of the Yoneda lemma. -/
def evalRepr (n : J) (Z : J ⥤ SSet.{u}) : mappingSpace (discreteCoyoneda n) Z ⟶ Z.obj n :=
  cotensorYonedaEquiv n _ Z (curryEquiv _ _ Z (𝟙 _))

/-- A map into `Map(Y_n, Z)` followed by evaluation is its Yoneda transpose. -/
theorem comp_evalRepr {X : SSet.{u}} (n : J) (Z : J ⥤ SSet.{u})
    (m : X ⟶ mappingSpace (discreteCoyoneda n) Z) :
    m ≫ evalRepr n Z = cotensorYonedaEquiv n X Z (curryEquiv X _ Z m) := by
  rw [evalRepr, ← cotensorYonedaEquiv_comp, ← curryEquiv_comp, Category.comp_id]

/-- The enriched Yoneda lemma: `Map(Y_n, Z) ≅ Z n`. -/
instance isIso_evalRepr (n : J) (Z : J ⥤ SSet.{u}) : IsIso (evalRepr n Z) := by
  rw [isIso_iff_yoneda_map_bijective]
  intro X
  have e : (fun m : X ⟶ mappingSpace (discreteCoyoneda n) Z => m ≫ evalRepr n Z) =
      cotensorYonedaEquiv n X Z ∘ curryEquiv X _ Z := funext fun m => comp_evalRepr n Z m
  rw [e]
  exact (cotensorYonedaEquiv n X Z).bijective.comp (curryEquiv X _ Z).bijective

/-- The mapping space out of the initial simplicial presheaf is a point. -/
def isTerminalMappingSpaceInitial (Z : J ⥤ SSet.{u}) :
    IsTerminal (mappingSpace (⊥_ (J ⥤ SSet.{u})) Z) :=
  IsTerminal.ofUniqueHom (fun X => (curryEquiv X _ Z).symm (initial.to _))
    fun X _ => (curryEquiv X _ Z).injective (initial.hom_ext _ _)

open SSet.KanHomotopy in
/-- For the map `∅ → Y_n`, the map `Map(Y_n, Z) → Map(∅, Z)` is a weak equivalence exactly when
`Z n` is weakly contractible: the source is `Z n` and the target is a point. -/
theorem weakEquivalences_mappingSpacePrecomp_initial_iff (n : J) (Z : J ⥤ SSet.{u}) :
    SSet.weakEquivalences (mappingSpacePrecomp (initial.to (discreteCoyoneda n)) Z) ↔
      SSet.weakEquivalences (stdSimplex.isTerminalObj₀.from (Z.obj n)) := by
  have : IsIso (stdSimplex.isTerminalObj₀.from (mappingSpace (⊥_ (J ⥤ SSet.{u})) Z)) :=
    isIso_of_isTerminal (isTerminalMappingSpaceInitial Z) stdSimplex.isTerminalObj₀ _
  constructor
  · intro h
    have e : stdSimplex.isTerminalObj₀.from (Z.obj n) = inv (evalRepr n Z) ≫
        mappingSpacePrecomp (initial.to (discreteCoyoneda n)) Z ≫
          stdSimplex.isTerminalObj₀.from _ := stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [e]
    exact weakEquivalences_comp (weakEquivalences_isIso _)
      (weakEquivalences_comp h (weakEquivalences_isIso _))
  · intro h
    have e : mappingSpacePrecomp (initial.to (discreteCoyoneda n)) Z = evalRepr n Z ≫
        stdSimplex.isTerminalObj₀.from (Z.obj n) ≫
          inv (stdSimplex.isTerminalObj₀.from (mappingSpace (⊥_ (J ⥤ SSet.{u})) Z)) :=
      (isTerminalMappingSpaceInitial Z).hom_ext _ _
    rw [e]
    exact weakEquivalences_comp (weakEquivalences_isIso _)
      (weakEquivalences_comp h (weakEquivalences_isIso _))

/-- On maps into a cotensor of `Z`, composition with the map `Y_n' ⟶ Y_n` of `f : n ⟶ n'` is a
bijection as soon as composition with `Z f` is one. -/
theorem bijective_discreteCoyonedaMap_comp {n n' : J} (f : n ⟶ n') (X : SSet.{u})
    (Z : J ⥤ SSet.{u}) (h : Function.Bijective fun v : X ⟶ Z.obj n => v ≫ Z.map f) :
    Function.Bijective fun ψ : discreteCoyoneda n ⟶ cotensor X Z => discreteCoyonedaMap f ≫ ψ := by
  have e : (fun ψ : discreteCoyoneda n ⟶ cotensor X Z => discreteCoyonedaMap f ≫ ψ) =
      (cotensorYonedaEquiv n' X Z).symm ∘ (fun v : X ⟶ Z.obj n => v ≫ Z.map f) ∘
        cotensorYonedaEquiv n X Z := by
    funext ψ
    exact ((cotensorYonedaEquiv n' X Z).symm_apply_eq.2 (cotensorYonedaEquiv_map f X Z ψ).symm).symm
  rw [e]
  exact (cotensorYonedaEquiv n' X Z).symm.bijective.comp
    (h.comp (cotensorYonedaEquiv n X Z).bijective)

/-- On maps into a cotensor of `Z`, composition with the map `Y_n' ⟶ Y_n` of `f : n ⟶ n'` is
injective as soon as composition with `Z f` is. -/
theorem injective_discreteCoyonedaMap_comp {n n' : J} (f : n ⟶ n') (X : SSet.{u})
    (Z : J ⥤ SSet.{u}) (h : Function.Injective fun v : X ⟶ Z.obj n => v ≫ Z.map f) :
    Function.Injective fun ψ : discreteCoyoneda n ⟶ cotensor X Z => discreteCoyonedaMap f ≫ ψ := by
  intro ψ ψ' e
  have e' := congrArg (cotensorYonedaEquiv n' X Z) e
  rw [cotensorYonedaEquiv_map, cotensorYonedaEquiv_map] at e'
  exact (cotensorYonedaEquiv n X Z).injective (h e')

/-- The codiscrete simplicial set on a nonempty type is weakly contractible: any two maps into
it are homotopic. -/
theorem weakEquivalences_from_codisc (T : Type u) [Nonempty T] :
    SSet.weakEquivalences (stdSimplex.isTerminalObj₀.from (SSet.codisc T)) := by
  intro W _
  let x₀ : Δ[0] ⟶ SSet.codisc T := SSet.codisc.ofVertices _ fun _ => Classical.arbitrary T
  refine ⟨fun g => ⟨x₀ ≫ g, ⟨?_⟩⟩, fun h h' ⟨H⟩ => ⟨?_⟩⟩
  · have H := SSet.homotopyComp
      (SSet.codisc.homotopy (stdSimplex.isTerminalObj₀.from (SSet.codisc T) ≫ x₀) (𝟙 _)) g
    rwa [Category.assoc, Category.id_comp] at H
  · have H' := SSet.KanHomotopy.homotopyPrecomp x₀ H
    have e : x₀ ≫ stdSimplex.isTerminalObj₀.from (SSet.codisc T) = 𝟙 _ :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    rwa [reassoc_of% e, reassoc_of% e] at H'

/-- Over an index category with a terminal object, the constant simplicial presheaf at the
codiscrete simplicial set on a nonempty type lifts against every levelwise monomorphism: a
labelling of the vertices of `A t₀` extends to `B t₀`, and every level maps to the terminal one.
In particular it is injectively fibrant. -/
theorem injectiveFibrations_const_codisc {t₀ : J} (ht : IsTerminal t₀) (T : Type u) [Nonempty T] :
    injectiveFibrations J (terminal.from ((Functor.const J).obj (SSet.codisc T))) := by
  intro A B i hi
  refine ⟨fun {f g} sq => ?_⟩
  have hmono : Function.Injective ((i.app t₀).app (op ⦋0⦌)) := by
    have h1 : Mono (i.app t₀) := hi.1 t₀
    have h2 : Mono ((i.app t₀).app (op ⦋0⦌)) := (NatTrans.mono_iff_mono_app _).1 h1 _
    exact (mono_iff_injective _).1 h2
  let L : B ⟶ (Functor.const J).obj (SSet.codisc T) :=
    { app j := B.map (ht.from j) ≫ SSet.codisc.extend (i.app t₀) (f.app t₀)
      naturality j j' u := by
        change B.map u ≫ B.map (ht.from j') ≫ _ = (B.map (ht.from j) ≫ _) ≫ 𝟙 _
        rw [Category.comp_id, ← Category.assoc, ← B.map_comp,
          ht.hom_ext (u ≫ ht.from j') (ht.from j)] }
  refine ⟨⟨{ l := L, fac_left := ?_, fac_right := terminal.hom_ext _ _ }⟩⟩
  ext j : 2
  change i.app j ≫ B.map (ht.from j) ≫ SSet.codisc.extend (i.app t₀) (f.app t₀) = f.app j
  rw [← Category.assoc, ← i.naturality, Category.assoc, SSet.codisc.comp_extend _ hmono]
  exact (f.naturality (ht.from j)).trans (Category.comp_id _)

/-- The map into the constant simplicial presheaf at a codiscrete simplicial set that labels every
vertex by `t`. -/
def constCodisc (A : J ⥤ SSet.{u}) {T : Type u} (t : T) :
    A ⟶ (Functor.const J).obj (SSet.codisc T) where
  app j := SSet.codisc.ofVertices (A.obj j) fun _ => t
  naturality _ _ _ := rfl

end SSet.MappingSpace
