import Canon.Lemmas.StatementNotions.WebsterWilliamson.OuterComplex
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Homology.HomotopyCategory.MappingCone

/-!
# The steps of the letters from cones of functors

A family of objects of a category with two families of operators of degree two and a functor to
complexes of modules give a complex of graded modules with operators.  If the functor for a longer
word is the cone of a natural map between two functors that come from the functor for the shorter
word, and the values of these on the family of objects are sums of copies of the family for the
shorter word, then the complex of the longer word arises from that of the shorter word by the step
of the letter.
-/

universe w v v' u u'

noncomputable section

namespace StatementNotions.WebsterWilliamson

open CategoryTheory Limits

/-- A family of objects indexed by the integers with two families of `n` commuting operators of
degree two. -/
structure OperatorFamily (D : Type u) [Category.{v} D] (n : ℕ) where
  /-- The objects. -/
  obj : ℤ → D
  /-- The operators of the first family. -/
  xl : Fin n → ∀ {s s' : ℤ}, s + 2 = s' → (obj s ⟶ obj s')
  /-- The operators of the second family. -/
  xr : Fin n → ∀ {s s' : ℤ}, s + 2 = s' → (obj s ⟶ obj s')
  xl_xl : ∀ (p q : Fin n) {s s' s'' : ℤ} (h : s + 2 = s') (h' : s' + 2 = s''),
    xl q h ≫ xl p h' = xl p h ≫ xl q h'
  xl_xr : ∀ (p q : Fin n) {s s' s'' : ℤ} (h : s + 2 = s') (h' : s' + 2 = s''),
    xl q h ≫ xr p h' = xr p h ≫ xl q h'

variable {k : Type} [CommRing k] {n : ℕ} {D : Type u} [Category.{v} D] {D' : Type u'}
  [Category.{v'} D']

/-- The complex of graded modules given by a family of objects with operators and a functor to
complexes of modules. -/
def OperatorFamily.outer (K : OperatorFamily D n)
    (N : D ⥤ CochainComplex (ModuleCat.{w} k) ℤ) : OuterComplex.{w} k n where
  X s c := (N.obj (K.obj s)).X c
  xl q c _ _ h := ((N.map (K.xl q h)).f c).hom
  xr q c _ _ h := ((N.map (K.xr q h)).f c).hom
  d s _ _ _ := ((N.obj (K.obj s)).d _ _).hom
  xl_xl p q c _ _ _ h h' m := by
    have := congrArg (fun f => (N.map f).f c) (K.xl_xl p q h h')
    simp only [Functor.map_comp, HomologicalComplex.comp_f] at this
    exact ConcreteCategory.congr_hom this m
  xr_xl p q c _ _ _ h h' m := by
    have := congrArg (fun f => (N.map f).f c) (K.xl_xr p q h h')
    simp only [Functor.map_comp, HomologicalComplex.comp_f] at this
    exact ConcreteCategory.congr_hom this m
  d_xl p _ _ _ _ h _ m := ConcreteCategory.congr_hom ((N.map (K.xl p h)).comm _ _) m

section MapAt

variable (N : D ⥤ CochainComplex (ModuleCat.{w} k) ℤ) (c : ℤ)

/-- The map that a functor to complexes of modules induces in position `c`. -/
def mapAt {E F : D} (f : E ⟶ F) : (N.obj E).X c →ₗ[k] (N.obj F).X c := ((N.map f).f c).hom

theorem mapAt_id {E : D} (m : (N.obj E).X c) : mapAt N c (𝟙 E) m = m := by
  simp [mapAt]

theorem mapAt_comp {E F G : D} (f : E ⟶ F) (g : F ⟶ G) (m : (N.obj E).X c) :
    mapAt N c (f ≫ g) m = mapAt N c g (mapAt N c f m) := by
  simp [mapAt]

theorem mapAt_d {E F : D} (f : E ⟶ F) (c' : ℤ) (m : (N.obj E).X c) :
    ((N.obj F).d c c').hom (mapAt N c f m) = mapAt N c' f (((N.obj E).d c c').hom m) :=
  ConcreteCategory.congr_hom ((N.map f).comm c c') m

variable [Preadditive D] [N.Additive]

theorem mapAt_add {E F : D} (f g : E ⟶ F) (m : (N.obj E).X c) :
    mapAt N c (f + g) m = mapAt N c f m + mapAt N c g m := by
  simp [mapAt, N.map_add]

theorem mapAt_sub {E F : D} (f g : E ⟶ F) (m : (N.obj E).X c) :
    mapAt N c (f - g) m = mapAt N c f m - mapAt N c g m := by
  simp [mapAt, N.map_sub]

theorem mapAt_zero {E F : D} (m : (N.obj E).X c) : mapAt N c (0 : E ⟶ F) m = 0 := by
  simp [mapAt, N.map_zero]

end MapAt

/-- The functor `N` is the cone of the map that the functor `F` makes of a natural map `γ` from `Γ`
to the identity. -/
structure ConeOf (N F : D ⥤ CochainComplex (ModuleCat.{w} k) ℤ) {Γ : D ⥤ D} (γ : Γ ⟶ 𝟭 D) where
  /-- The inclusion of the target of the map. -/
  inr : ∀ (E : D) (c : ℤ), (F.obj E).X c →ₗ[k] (N.obj E).X c
  /-- The inclusion of the source of the map. -/
  inl : ∀ (E : D) {c c' : ℤ}, c + 1 = c' → (F.obj (Γ.obj E)).X c' →ₗ[k] (N.obj E).X c
  map_inr : ∀ {E E' : D} (f : E ⟶ E') (c : ℤ) (m : (F.obj E).X c),
    mapAt N c f (inr E c m) = inr E' c (mapAt F c f m)
  map_inl : ∀ {E E' : D} (f : E ⟶ E') {c c' : ℤ} (h : c + 1 = c') (m : (F.obj (Γ.obj E)).X c'),
    mapAt N c f (inl E h m) = inl E' h (mapAt F c' (Γ.map f) m)
  d_inr : ∀ (E : D) (c c' : ℤ) (m : (F.obj E).X c),
    ((N.obj E).d c c').hom (inr E c m) = inr E c' (((F.obj E).d c c').hom m)
  d_inl : ∀ (E : D) {c c' c'' : ℤ} (h : c + 1 = c') (h' : c' + 1 = c'')
    (m : (F.obj (Γ.obj E)).X c'), ((N.obj E).d c c').hom (inl E h m) =
      inr E c' (mapAt F c' (γ.app E) m) - inl E h' (((F.obj (Γ.obj E)).d c' c'').hom m)
  bijective : ∀ (E : D) {c c' : ℤ} (h : c + 1 = c'),
    Function.Bijective fun m : (F.obj (Γ.obj E)).X c' × (F.obj E).X c => inl E h m.1 + inr E c m.2

/-- The functor `N` is the cone of the map that the functor `F` makes of a natural map `γ` from the
identity to `Γ`, shifted so that the source keeps its positions. -/
structure CoconeOf (N F : D ⥤ CochainComplex (ModuleCat.{w} k) ℤ) {Γ : D ⥤ D} (γ : 𝟭 D ⟶ Γ) where
  /-- The inclusion of the source of the map. -/
  inl : ∀ (E : D) (c : ℤ), (F.obj E).X c →ₗ[k] (N.obj E).X c
  /-- The inclusion of the target of the map. -/
  inr : ∀ (E : D) {c c' : ℤ}, c + 1 = c' → (F.obj (Γ.obj E)).X c →ₗ[k] (N.obj E).X c'
  map_inl : ∀ {E E' : D} (f : E ⟶ E') (c : ℤ) (m : (F.obj E).X c),
    mapAt N c f (inl E c m) = inl E' c (mapAt F c f m)
  map_inr : ∀ {E E' : D} (f : E ⟶ E') {c c' : ℤ} (h : c + 1 = c') (m : (F.obj (Γ.obj E)).X c),
    mapAt N c' f (inr E h m) = inr E' h (mapAt F c (Γ.map f) m)
  d_inl : ∀ (E : D) {c c' : ℤ} (h : c + 1 = c') (m : (F.obj E).X c),
    ((N.obj E).d c c').hom (inl E c m) =
      inl E c' (((F.obj E).d c c').hom m) + inr E h (mapAt F c (γ.app E) m)
  d_inr : ∀ (E : D) {c c' c'' : ℤ} (h : c + 1 = c') (h' : c' + 1 = c'')
    (m : (F.obj (Γ.obj E)).X c), ((N.obj E).d c' c'').hom (inr E h m) =
      -inr E h' (((F.obj (Γ.obj E)).d c c').hom m)
  bijective : ∀ (E : D) {c c' : ℤ} (h : c + 1 = c'),
    Function.Bijective fun m : (F.obj E).X c' × (F.obj (Γ.obj E)).X c => inl E c' m.1 + inr E h m.2

/-- The values of the functor `P` on a family of objects with operators are sums of two copies of
another such family, as for the cohomology of a projective line bundle: the operators with numbers
other than `i` and `j` are unchanged, those numbered `i` and `j` have the same sum and the same
product as before. -/
structure BundleStep [Preadditive D] [HasBinaryBiproducts D] (K : OperatorFamily D n)
    (K' : OperatorFamily D' n) (P : D' ⥤ D) (i j : Fin n) where
  /-- The unit. -/
  v : ∀ s : ℤ, K.obj s ⟶ P.obj (K'.obj s)
  v_xl : ∀ (q : Fin n) {s s' : ℤ} (h : s + 2 = s'), q ≠ i → q ≠ j →
    v s ≫ P.map (K'.xl q h) = K.xl q h ≫ v s'
  v_add : ∀ {s s' : ℤ} (h : s + 2 = s'),
    v s ≫ P.map (K'.xl i h) + v s ≫ P.map (K'.xl j h) = (K.xl i h + K.xl j h) ≫ v s'
  v_mul : ∀ {s s' s'' : ℤ} (h : s + 2 = s') (h' : s' + 2 = s''),
    v s ≫ P.map (K'.xl j h) ≫ P.map (K'.xl i h') = K.xl j h ≫ K.xl i h' ≫ v s''
  v_xr : ∀ (q : Fin n) {s s' : ℤ} (h : s + 2 = s'),
    v s ≫ P.map (K'.xr q h) = K.xr q h ≫ v s'
  isIso : ∀ {s s' : ℤ} (h : s + 2 = s'),
    IsIso (biprod.desc (v s') (v s ≫ P.map (K'.xl i h)))

namespace BundleStep

variable [Preadditive D] [HasBinaryBiproducts D] {K : OperatorFamily D n}
  {K' : OperatorFamily D' n} {P : D' ⥤ D} {i j : Fin n} (S : BundleStep K K' P i j)

/-- The splitting into two copies. -/
def splitting {s s' : ℤ} (h : s + 2 = s') : K.obj s' ⊞ K.obj s ≅ P.obj (K'.obj s') :=
  have := S.isIso h
  asIso (biprod.desc (S.v s') (S.v s ≫ P.map (K'.xl i h)))

section Splitting

variable {s s' : ℤ} (h : s + 2 = s')

/-- The first coordinate of the splitting. -/
def fst : P.obj (K'.obj s') ⟶ K.obj s' := (S.splitting h).inv ≫ biprod.fst

/-- The second coordinate of the splitting. -/
def snd : P.obj (K'.obj s') ⟶ K.obj s := (S.splitting h).inv ≫ biprod.snd

theorem v_inv : S.v s' ≫ (S.splitting h).inv = biprod.inl := by
  rw [Iso.comp_inv_eq, splitting, asIso_hom, biprod.inl_desc]

theorem v_xl_inv : S.v s ≫ P.map (K'.xl i h) ≫ (S.splitting h).inv = biprod.inr := by
  rw [← Category.assoc, Iso.comp_inv_eq, splitting, asIso_hom, biprod.inr_desc]

theorem v_fst : S.v s' ≫ S.fst h = 𝟙 _ := by
  rw [fst, ← Category.assoc, v_inv, biprod.inl_fst]

theorem v_snd : S.v s' ≫ S.snd h = 0 := by
  rw [snd, ← Category.assoc, v_inv, biprod.inl_snd]

theorem v_xl_fst : S.v s ≫ P.map (K'.xl i h) ≫ S.fst h = 0 := by
  have := congrArg (· ≫ biprod.fst) (S.v_xl_inv h)
  simpa [fst] using this

theorem v_xl_snd : S.v s ≫ P.map (K'.xl i h) ≫ S.snd h = 𝟙 _ := by
  have := congrArg (· ≫ biprod.snd) (S.v_xl_inv h)
  simpa [snd] using this

theorem fst_v_add : S.fst h ≫ S.v s' + S.snd h ≫ S.v s ≫ P.map (K'.xl i h) = 𝟙 _ := by
  rw [← cancel_epi (S.splitting h).hom]
  ext <;> simp [fst, snd, splitting]

variable (N : D ⥤ CochainComplex (ModuleCat.{w} k) ℤ) [N.Additive]

/-- The splitting into two copies, after a functor to complexes of modules. -/
def splittingAt (c : ℤ) : (N.obj (K.obj s')).X c × (N.obj (K.obj s)).X c ≃
    (N.obj (P.obj (K'.obj s'))).X c where
  toFun m := mapAt N c (S.v s') m.1 + mapAt N c (S.v s ≫ P.map (K'.xl i h)) m.2
  invFun m := (mapAt N c (S.fst h) m, mapAt N c (S.snd h) m)
  left_inv m := by
    refine Prod.ext ?_ ?_
    · simp only [map_add, ← mapAt_comp, Category.assoc, S.v_fst, S.v_xl_fst, mapAt_id, mapAt_zero,
        add_zero]
    · simp only [map_add, ← mapAt_comp, Category.assoc, S.v_snd, S.v_xl_snd, mapAt_id, mapAt_zero,
        zero_add]
  right_inv m := by
    simp only [← mapAt_comp, ← mapAt_add, S.fst_v_add, mapAt_id]

end Splitting

section Step

variable {N : D ⥤ CochainComplex (ModuleCat.{w} k) ℤ}
  {N' : D' ⥤ CochainComplex (ModuleCat.{w} k) ℤ}
  {ι : ∀ (E : D') (c : ℤ), (N.obj (P.obj E)).X c →ₗ[k] (N'.obj E).X c}
  (hι : ∀ {E E' : D'} (f : E ⟶ E') (c : ℤ) (m : (N.obj (P.obj E)).X c),
    mapAt N' c f (ι E c m) = ι E' c (mapAt N c (P.map f) m))

include hι in
theorem map_v {s s' : ℤ} (f : K'.obj s ⟶ K'.obj s') (c : ℤ) (m : (N.obj (K.obj s)).X c) :
    mapAt N' c f (ι (K'.obj s) c (mapAt N c (S.v s) m)) =
      ι (K'.obj s') c (mapAt N c (S.v s ≫ P.map f) m) :=
  (hι f c _).trans (congrArg (ι _ c) (mapAt_comp N c (S.v s) (P.map f) m).symm)

/-- The copy of the complex of the shorter word that comes from the unit. -/
def step [N.Additive] : OuterComplex.Step (K.outer N) (K'.outer N') i j where
  v s c := ι (K'.obj s) c ∘ₗ mapAt N c (S.v s)
  xl_v q c s s' h m hi hj := by
    refine (S.map_v hι (K'.xl q h) c m).trans (congrArg (ι _ c) ?_)
    exact (congrArg (mapAt N c · m) (S.v_xl q h hi hj)).trans (mapAt_comp N c _ _ m)
  add_v c s s' h m := by
    refine (congrArg₂ (· + ·) (S.map_v hι (K'.xl i h) c m) (S.map_v hι (K'.xl j h) c m)).trans ?_
    refine ((ι _ c).map_add _ _).symm.trans (congrArg (ι _ c) ?_)
    refine (mapAt_add N c _ _ m).symm.trans ((congrArg (mapAt N c · m) (S.v_add h)).trans ?_)
    exact (mapAt_comp N c _ _ m).trans (congrArg (mapAt N c (S.v s')) (mapAt_add N c _ _ m))
  mul_v c s s' s'' h h' m := by
    refine (congrArg (mapAt N' c (K'.xl i h')) (S.map_v hι (K'.xl j h) c m)).trans ?_
    refine (hι (K'.xl i h') c _).trans (congrArg (ι _ c) ?_)
    refine (mapAt_comp N c _ _ m).symm.trans ?_
    refine (congrArg (mapAt N c · m) ((Category.assoc _ _ _).trans (S.v_mul h h'))).trans ?_
    exact (mapAt_comp N c _ _ m).trans (mapAt_comp N c _ _ _)
  xr_v q c s s' h m := by
    refine (S.map_v hι (K'.xr q h) c m).trans (congrArg (ι _ c) ?_)
    exact (congrArg (mapAt N c · m) (S.v_xr q h)).trans (mapAt_comp N c _ _ m)

end Step

/-- The functor `Γ` with its map to the identity is the part of the family away from an open piece
on which the family for the longer word is that for the shorter word, the operator `i` being the
old operator `j`. -/
structure OpenPart (Γ : D' ⥤ D') (γ : Γ ⟶ 𝟭 D') where
  /-- The restriction to the open piece. -/
  ρ : ∀ s, P.obj (K'.obj s) ⟶ K.obj s
  v_ρ : ∀ s, S.v s ≫ ρ s = 𝟙 _
  xl_ρ : ∀ {s s' : ℤ} (h : s + 2 = s'), S.v s ≫ P.map (K'.xl i h) ≫ ρ s' = K.xl j h
  γ_ρ : ∀ s, P.map (γ.app (K'.obj s)) ≫ ρ s = 0
  mono : ∀ s, Mono (P.map (γ.app (K'.obj s)))
  exists_lift : ∀ {s : ℤ} {T : D} (f : T ⟶ P.obj (K'.obj s)), f ≫ ρ s = 0 →
    ∃ g : T ⟶ P.obj (Γ.obj (K'.obj s)), g ≫ P.map (γ.app (K'.obj s)) = f

namespace OpenPart

variable {S} {Γ : D' ⥤ D'} {γ : Γ ⟶ 𝟭 D'} (O : S.OpenPart Γ γ)

include O in
theorem exists_κ {s s' : ℤ} (h : s + 2 = s') : ∃ g : K.obj s ⟶ P.obj (Γ.obj (K'.obj s')),
    g ≫ P.map (γ.app (K'.obj s')) = S.v s ≫ P.map (K'.xl i h) - K.xl j h ≫ S.v s' :=
  O.exists_lift _ (by rw [Preadditive.sub_comp, Category.assoc, Category.assoc, O.xl_ρ, O.v_ρ,
    Category.comp_id, sub_self])

/-- The part away from the open piece is a copy of the family for the shorter word, in degrees
raised by two. -/
def κ {s s' : ℤ} (h : s + 2 = s') : K.obj s ⟶ P.obj (Γ.obj (K'.obj s')) := (O.exists_κ h).choose

theorem κ_γ {s s' : ℤ} (h : s + 2 = s') : O.κ h ≫ P.map (γ.app (K'.obj s')) =
    S.v s ≫ P.map (K'.xl i h) - K.xl j h ≫ S.v s' :=
  (O.exists_κ h).choose_spec

theorem κ_snd {s s' : ℤ} (h : s + 2 = s') :
    O.κ h ≫ P.map (γ.app (K'.obj s')) ≫ S.snd h = 𝟙 _ := by
  have := congrArg (· ≫ S.snd h) (O.κ_γ h)
  simpa [S.v_xl_snd, S.v_snd] using this

theorem snd_κ {s s' : ℤ} (h : s + 2 = s') :
    (P.map (γ.app (K'.obj s')) ≫ S.snd h) ≫ O.κ h = 𝟙 _ := by
  have := O.mono s'
  rw [← cancel_mono (P.map (γ.app (K'.obj s'))), Category.assoc, κ_γ, Category.id_comp]
  have h₁ : S.fst h + S.snd h ≫ K.xl j h = O.ρ s' := by
    have := congrArg (· ≫ O.ρ s') (S.fst_v_add h)
    simpa [O.v_ρ, O.xl_ρ] using this
  have h₂ := congrArg (P.map (γ.app (K'.obj s')) ≫ ·) h₁
  have h₃ := (congrArg (P.map (γ.app (K'.obj s')) ≫ ·) (S.fst_v_add h)).trans (Category.comp_id _)
  simp only [Preadditive.comp_add, O.γ_ρ] at h₂ h₃
  have h₄ := congrArg (· ≫ S.v s') (eq_neg_of_add_eq_zero_left h₂)
  simp only [Category.assoc, Preadditive.neg_comp] at h₄
  refine Eq.trans ?_ h₃
  rw [h₄, Preadditive.comp_sub, Category.assoc, Category.assoc]
  abel

theorem κ_xl (q : Fin n) {s s' s'' : ℤ} (h : s + 2 = s') (h' : s' + 2 = s'') :
    O.κ h ≫ P.map (Γ.map (K'.xl q h')) = K.xl q h ≫ O.κ h' := by
  have := O.mono s''
  have h₀ : P.map (Γ.map (K'.xl q h')) ≫ P.map (γ.app (K'.obj s'')) =
      P.map (γ.app (K'.obj s')) ≫ P.map (K'.xl q h') := by
    rw [← P.map_comp, ← P.map_comp]
    exact congrArg P.map (γ.naturality (K'.xl q h'))
  have h₁ := congrArg (· ≫ P.map (K'.xl q h')) (O.κ_γ h)
  rw [← cancel_mono (P.map (γ.app (K'.obj s''))), Category.assoc, h₀, Category.assoc, O.κ_γ,
    ← Category.assoc]
  refine h₁.trans ?_
  simp only [Preadditive.sub_comp, Preadditive.comp_sub, Category.assoc]
  have h₂ : P.map (K'.xl i h) ≫ P.map (K'.xl q h') = P.map (K'.xl q h) ≫ P.map (K'.xl i h') := by
    rw [← P.map_comp, ← P.map_comp, K'.xl_xl]
  by_cases hi : q = i
  · subst hi
    have h₃ := congrArg (· ≫ P.map (K'.xl q h')) (S.v_add h)
    simp only [Preadditive.add_comp, Category.assoc, S.v_mul h h'] at h₃
    have h₄ := congrArg (· ≫ S.v s'') (K.xl_xl q j h h')
    simp only [Category.assoc] at h₄
    rw [eq_sub_of_add_eq h₃, h₄]
    abel
  by_cases hj : q = j
  · subst hj
    have h₃ := congrArg (K.xl q h ≫ ·) (S.v_add h')
    simp only [Preadditive.comp_add, Preadditive.add_comp] at h₃
    rw [h₂, S.v_mul h h', eq_sub_of_add_eq' h₃]
    abel
  · rw [h₂, ← Category.assoc, S.v_xl q h hi hj, S.v_xl q h' hi hj, Category.assoc,
      ← Category.assoc (K.xl j h), K.xl_xl, Category.assoc]

theorem κ_xr (q : Fin n) {s s' s'' : ℤ} (h : s + 2 = s') (h' : s' + 2 = s'') :
    O.κ h ≫ P.map (Γ.map (K'.xr q h')) = K.xr q h ≫ O.κ h' := by
  have := O.mono s''
  have h₀ : P.map (Γ.map (K'.xr q h')) ≫ P.map (γ.app (K'.obj s'')) =
      P.map (γ.app (K'.obj s')) ≫ P.map (K'.xr q h') := by
    rw [← P.map_comp, ← P.map_comp]
    exact congrArg P.map (γ.naturality (K'.xr q h'))
  have h₁ := congrArg (· ≫ P.map (K'.xr q h')) (O.κ_γ h)
  rw [← cancel_mono (P.map (γ.app (K'.obj s''))), Category.assoc, h₀, Category.assoc, O.κ_γ,
    ← Category.assoc]
  refine h₁.trans ?_
  have h₂ : P.map (K'.xl i h) ≫ P.map (K'.xr q h') = P.map (K'.xr q h) ≫ P.map (K'.xl i h') := by
    rw [← P.map_comp, ← P.map_comp, K'.xl_xr]
  simp only [Preadditive.sub_comp, Preadditive.comp_sub, Category.assoc]
  rw [h₂, ← Category.assoc, S.v_xr q h, S.v_xr q h', Category.assoc, ← Category.assoc (K.xl j h),
    K.xl_xr, Category.assoc]

section UnitStep

variable {N : D ⥤ CochainComplex (ModuleCat.{w} k) ℤ}
  {N' : D' ⥤ CochainComplex (ModuleCat.{w} k) ℤ} (C : ConeOf N' (P ⋙ N) γ)

theorem map_u {s s' s'' : ℤ} (h : s + 2 = s') (f : K'.obj s' ⟶ K'.obj s'') {c c' : ℤ}
    (hc : c + 1 = c') (m : (N.obj (K.obj s)).X c') :
    mapAt N' c f (C.inl (K'.obj s') hc (mapAt N c' (O.κ h) m)) =
      C.inl (K'.obj s'') hc (mapAt N c' (O.κ h ≫ P.map (Γ.map f)) m) :=
  (C.map_inl f hc _).trans (congrArg (C.inl _ hc) (mapAt_comp N c' (O.κ h) _ m).symm)

variable [N.Additive]

theorem d_u {s s' c c' c'' : ℤ} (h : s + 2 = s') (hc : c + 1 = c') (hc' : c' + 1 = c'')
    (m : (N.obj (K.obj s)).X c') :
    ((N'.obj (K'.obj s')).d c c').hom (C.inl (K'.obj s') hc (mapAt N c' (O.κ h) m)) =
      -C.inl (K'.obj s') hc' (mapAt N c'' (O.κ h) (((N.obj (K.obj s)).d c' c'').hom m)) +
        (C.inr (K'.obj s') c' (mapAt N c' (S.v s ≫ P.map (K'.xl i h)) m) -
          C.inr (K'.obj s') c' (mapAt N c' (S.v s') (mapAt N c' (K.xl j h) m))) := by
  have h₁ : mapAt N c' (P.map (γ.app (K'.obj s'))) (mapAt N c' (O.κ h) m) =
      mapAt N c' (S.v s ≫ P.map (K'.xl i h)) m - mapAt N c' (S.v s') (mapAt N c' (K.xl j h) m) := by
    rw [← mapAt_comp, O.κ_γ, mapAt_sub, mapAt_comp N c' (K.xl j h)]
  have h₂ := congrArg (C.inr (K'.obj s') c') h₁
  rw [map_sub] at h₂
  refine (C.d_inl _ hc hc' _).trans ?_
  rw [← h₂, ← mapAt_d, sub_eq_neg_add]
  rfl

theorem bijective {s s' c c' : ℤ} (h : s + 2 = s') (hc : c + 1 = c') :
    Function.Bijective fun m : (N.obj (K.obj s)).X c' × (N.obj (K.obj s')).X c ×
        (N.obj (K.obj s)).X c =>
      C.inl (K'.obj s') hc (mapAt N c' (O.κ h) m.1) +
        C.inr (K'.obj s') c (mapAt N c (S.v s') m.2.1) +
        C.inr (K'.obj s') c (mapAt N c (S.v s ≫ P.map (K'.xl i h)) m.2.2) := by
  let e : (N.obj (K.obj s)).X c' ≃ (N.obj (P.obj (Γ.obj (K'.obj s')))).X c' :=
    { toFun := mapAt N c' (O.κ h)
      invFun := mapAt N c' (P.map (γ.app (K'.obj s')) ≫ S.snd h)
      left_inv := fun m => by rw [← mapAt_comp, O.κ_snd, mapAt_id]
      right_inv := fun m => by rw [← mapAt_comp, O.snd_κ, mapAt_id] }
  convert (C.bijective (K'.obj s') hc).comp (e.prodCongr (S.splittingAt h N c)).bijective using 2
    with m
  exact (add_assoc _ _ _).trans (congrArg _ ((C.inr _ c).map_add _ _).symm)

/-- The complex of the longer word arises from that of the shorter one by the step of a crossing
whose complex is `R → B`. -/
def unitStep : OuterComplex.UnitStep (K.outer N) (K'.outer N') i j where
  toStep := S.step C.map_inr
  u {s s' c c'} h hc := C.inl (K'.obj s') hc ∘ₗ mapAt N c' (O.κ h)
  unit := 1
  xl_u q {s s' s'' c c'} h h' hc m := by
    refine (O.map_u C h (K'.xl q h') hc m).trans (congrArg (C.inl _ hc) ?_)
    exact (congrArg (mapAt N c' · m) (O.κ_xl q h h')).trans (mapAt_comp N c' _ _ m)
  xr_u q {s s' s'' c c'} h h' hc m := by
    refine (O.map_u C h (K'.xr q h') hc m).trans (congrArg (C.inl _ hc) ?_)
    exact (congrArg (mapAt N c' · m) (O.κ_xr q h h')).trans (mapAt_comp N c' _ _ m)
  d_v s c c' hc m := (C.d_inr _ c c' _).trans (congrArg (C.inr _ c') (mapAt_d N c _ c' m))
  d_u {s s' c c' c''} h hc hc' m := by
    refine (O.d_u C h hc hc' m).trans ?_
    refine congrArg (-C.inl (K'.obj s') hc' (mapAt N c'' (O.κ h) _) + ·) ?_
    rw [Units.val_one, one_smul]
    exact congrArg (· - _) (S.map_v C.map_inr (K'.xl i h) c' m).symm
  bijective {s s' c c'} h hc := by
    refine (congrArg Function.Bijective (funext fun m => ?_)).mpr (O.bijective C h hc)
    exact congrArg₂ (fun x y : (N'.obj (K'.obj s')).X c => x + y) rfl
      (S.map_v C.map_inr (K'.xl i h) c m.2.2)

end UnitStep

end OpenPart

/-- The functor `Γ` with its map from the identity is the restriction to a closed piece on which the
family for the longer word is that for the shorter word, the operator `i` being the old one. -/
structure ClosedPart (Γ : D' ⥤ D') (γ : 𝟭 D' ⟶ Γ) where
  isIso : ∀ s, IsIso (S.v s ≫ P.map (γ.app (K'.obj s)))
  xl_γ : ∀ {s s' : ℤ} (h : s + 2 = s'), S.v s ≫ P.map (K'.xl i h) ≫ P.map (γ.app (K'.obj s')) =
    K.xl i h ≫ S.v s' ≫ P.map (γ.app (K'.obj s'))

namespace ClosedPart

variable {S} {Γ : D' ⥤ D'} {γ : 𝟭 D' ⟶ Γ} (O : S.ClosedPart Γ γ)

variable (S γ) in
/-- The closed piece is a copy of the family for the shorter word. -/
def κ (s : ℤ) : K.obj s ⟶ P.obj (Γ.obj (K'.obj s)) := S.v s ≫ P.map (γ.app (K'.obj s))

theorem κ_map {s s' : ℤ} (f : K'.obj s ⟶ K'.obj s') :
    κ S γ s ≫ P.map (Γ.map f) = S.v s ≫ P.map f ≫ P.map (γ.app (K'.obj s')) := by
  rw [κ, Category.assoc, ← P.map_comp, ← P.map_comp]
  exact congrArg (S.v s ≫ P.map ·) (γ.naturality f).symm

include O in
theorem κ_xl (q : Fin n) {s s' : ℤ} (h : s + 2 = s') :
    κ S γ s ≫ P.map (Γ.map (K'.xl q h)) = K.xl q h ≫ κ S γ s' := by
  rw [κ_map, κ]
  by_cases hi : q = i
  · subst hi
    exact O.xl_γ h
  by_cases hj : q = j
  · subst hj
    have h₁ := congrArg (· ≫ P.map (γ.app (K'.obj s'))) (S.v_add h)
    simp only [Preadditive.add_comp, Category.assoc] at h₁
    exact add_left_cancel ((congrArg (· + _) (O.xl_γ h).symm).trans h₁)
  · rw [← Category.assoc, ← Category.assoc, S.v_xl q h hi hj]

theorem κ_xr (q : Fin n) {s s' : ℤ} (h : s + 2 = s') :
    κ S γ s ≫ P.map (Γ.map (K'.xr q h)) = K.xr q h ≫ κ S γ s' := by
  rw [κ_map, κ, ← Category.assoc, ← Category.assoc, S.v_xr q h]

section MulStep

variable {N : D ⥤ CochainComplex (ModuleCat.{w} k) ℤ}
  {N' : D' ⥤ CochainComplex (ModuleCat.{w} k) ℤ} (C : CoconeOf N' (P ⋙ N) γ)

theorem map_u {s s' : ℤ} (f : K'.obj s ⟶ K'.obj s') {c c' : ℤ} (hc : c + 1 = c')
    (m : (N.obj (K.obj s)).X c) :
    mapAt N' c' f (C.inr (K'.obj s) hc (mapAt N c (κ S γ s) m)) =
      C.inr (K'.obj s') hc (mapAt N c (κ S γ s ≫ P.map (Γ.map f)) m) :=
  (C.map_inr f hc _).trans (congrArg (C.inr _ hc) (mapAt_comp N c (κ S γ s) _ m).symm)

theorem d_v (s : ℤ) {c c' : ℤ} (hc : c + 1 = c') (m : (N.obj (K.obj s)).X c) :
    ((N'.obj (K'.obj s)).d c c').hom (C.inl (K'.obj s) c (mapAt N c (S.v s) m)) =
      C.inl (K'.obj s) c' (mapAt N c' (S.v s) (((N.obj (K.obj s)).d c c').hom m)) +
        C.inr (K'.obj s) hc (mapAt N c (κ S γ s) m) := by
  refine (C.d_inl _ hc _).trans ?_
  rw [← mapAt_d, κ, mapAt_comp]
  rfl

theorem d_u (s : ℤ) {c c' c'' : ℤ} (hc : c + 1 = c') (hc' : c' + 1 = c'')
    (m : (N.obj (K.obj s)).X c) :
    ((N'.obj (K'.obj s)).d c' c'').hom (C.inr (K'.obj s) hc (mapAt N c (κ S γ s) m)) =
      -C.inr (K'.obj s) hc' (mapAt N c' (κ S γ s) (((N.obj (K.obj s)).d c c').hom m)) := by
  refine (C.d_inr _ hc hc' _).trans ?_
  rw [← mapAt_d]
  rfl

variable [N.Additive]

include O in
theorem bijective {s s' c c' : ℤ} (h : s + 2 = s') (hc : c + 1 = c') :
    Function.Bijective fun m : (N.obj (K.obj s')).X c' × (N.obj (K.obj s)).X c' ×
        (N.obj (K.obj s')).X c =>
      C.inl (K'.obj s') c' (mapAt N c' (S.v s') m.1) +
        C.inl (K'.obj s') c' (mapAt N c' (S.v s ≫ P.map (K'.xl i h)) m.2.1) +
        C.inr (K'.obj s') hc (mapAt N c (κ S γ s') m.2.2) := by
  have := O.isIso s'
  let e : (N.obj (K.obj s')).X c ≃ (N.obj (P.obj (Γ.obj (K'.obj s')))).X c :=
    { toFun := mapAt N c (κ S γ s')
      invFun := mapAt N c (inv (S.v s' ≫ P.map (γ.app (K'.obj s'))))
      left_inv := fun m => by rw [← mapAt_comp, κ, IsIso.hom_inv_id, mapAt_id]
      right_inv := fun m => by rw [← mapAt_comp, κ, IsIso.inv_hom_id, mapAt_id] }
  refine (congrArg Function.Bijective (funext fun m => ?_)).mpr
    ((C.bijective (K'.obj s') hc).comp (((S.splittingAt h N c').prodCongr e).bijective.comp
      (Equiv.prodAssoc _ _ _).symm.bijective))
  exact congrArg (· + _) ((C.inl _ c').map_add _ _).symm

/-- The complex of the longer word arises from that of the shorter one by the step of a crossing
whose complex is `B → R`. -/
def mulStep : OuterComplex.MulStep (K.outer N) (K'.outer N') i j where
  toStep := S.step C.map_inl
  u s c c' hc := C.inr (K'.obj s) hc ∘ₗ mapAt N c (κ S γ s)
  unit := 1
  xl_u q {s s' c c'} h hc m := by
    refine (map_u C (K'.xl q h) hc m).trans (congrArg (C.inr _ hc) ?_)
    exact (congrArg (mapAt N c · m) (O.κ_xl q h)).trans (mapAt_comp N c _ _ m)
  xr_u q {s s' c c'} h hc m := by
    refine (map_u C (K'.xr q h) hc m).trans (congrArg (C.inr _ hc) ?_)
    exact (congrArg (mapAt N c · m) (κ_xr q h)).trans (mapAt_comp N c _ _ m)
  d_v s {c c'} hc m := by
    refine (d_v C s hc m).trans ?_
    rw [Units.val_one, one_smul]
    rfl
  d_u s {c c' c''} hc hc' m := d_u C s hc hc' m
  bijective {s s' c c'} h hc := by
    refine (congrArg Function.Bijective (funext fun m => ?_)).mpr (O.bijective C h hc)
    exact congrArg (fun x : (N'.obj (K'.obj s')).X c' =>
      C.inl (K'.obj s') c' (mapAt N c' (S.v s') m.1) + x +
        C.inr (K'.obj s') hc (mapAt N c (κ S γ s') m.2.2))
      (S.map_v C.map_inl (K'.xl i h) c' m.2.1)

end MulStep

end ClosedPart

end BundleStep

end StatementNotions.WebsterWilliamson
