import Canon.Lemmas.CategoryTheory.StableSystem.ExtendHom

/-!
# Stable systems are the colimit of the levels

For linear functors `F n : C n ⥤ C (n + 1)` the objects of a level spread to stable systems. This
gives functors from the levels to the category of stable systems, compatible with the functors
`F n`, and every system comes from a level. The functors from the levels are universal: compatible
functors on the levels give a functor on stable systems, unique up to one isomorphism, and natural
transformations of functors on stable systems are the compatible families of natural
transformations on the levels. When the functors `F n` are fully faithful, so are those from the
levels.

## Main definitions

* `CategoryTheory.StableSystemCat.ofLevel`: the functor from a level.
* `CategoryTheory.StableSystemCat.ofLevelIso`: its compatibility with `F n`.
* `CategoryTheory.StableSystemCat.ofLevelObjIso`: a system comes from its members.
* `CategoryTheory.StableSystemCat.lift`: the functor given by a compatible family.

## Main results

* `CategoryTheory.StableSystemCat.extendHom_surjective`: maps of systems along full functors.
* `CategoryTheory.StableSystemCat.existsUnique_natTrans`: natural transformations.
* `CategoryTheory.StableSystemCat.existsUnique_iso_lift`: uniqueness of the functor.
-/

noncomputable section

universe w v u v' u'

namespace CategoryTheory.StableSystemCat

open StableSystem

private theorem hom_comp_comp {E : Type u} [Category.{v} E] {X Y Z W V V' : E} (a : X ≅ Y)
    (b : Y ≅ Z) (c : W ≅ Z) (d : Z ⟶ V') (e : V ≅ V') :
    a.hom ≫ b.hom ≫ d = (a ≪≫ b ≪≫ c.symm).hom ≫ (c.hom ≫ d ≫ e.inv) ≫ e.hom := by
  simp

variable {R : Type w} [CommRing R] {C : ℕ → Type u} [∀ n, Category.{v} (C n)]
  [∀ n, Preadditive (C n)] [∀ n, Linear R (C n)]
  {F : ∀ n, C n ⥤ C (n + 1)} [∀ n, (F n).Additive] [∀ n, (F n).Linear R]

/-- The extension of a map from a level is that of its image at the next level. -/
theorem extendHom_succ {A B : StableSystemCat R F} {n : ℕ} (hA : StableSystem.start A ≤ n)
    (hB : StableSystem.start B ≤ n) (g : StableSystem.obj A n ⟶ StableSystem.obj B n) :
    extendHom (R := R) hA hB g =
      extendHom (hA.trans n.le_succ) (hB.trans n.le_succ)
        ((StableSystem.iso A n hA).inv ≫ (F n).map g ≫ (StableSystem.iso B n hB).hom) := by
  obtain ⟨f, rfl, hf⟩ := exists_germ_extend (R := R) hA hB g
  rw [← germ_eq_extendHom hA hB hf, hf n le_rfl hA hB, Iso.inv_hom_id_assoc]
  exact germ_eq_extendHom _ _ fun i hi => hf i (n.le_succ.trans hi)

/-- Along full functors every map of systems extends a map at each level where both are stable. -/
theorem extendHom_surjective [∀ n, (F n).Full] {A B : StableSystemCat R F} {n : ℕ}
    (hA : StableSystem.start A ≤ n) (hB : StableSystem.start B ≤ n) :
    Function.Surjective (extendHom (R := R) hA hB) := by
  intro f
  obtain ⟨m, hm⟩ := exists_eq_extendHom f
  obtain ⟨i, hi, hn⟩ : ∃ i, m ≤ i ∧ n ≤ i := ⟨_, le_max_left _ _, le_max_right _ _⟩
  have h : ∃ g, extendHom (hA.trans hn) (hB.trans hn) g = f :=
    (hm i hi (hA.trans hn) (hB.trans hn)).imp fun _ h => h.symm
  clear hm hi
  induction i, hn using Nat.le_induction with
  | base => exact h
  | succ i hi ih =>
    obtain ⟨g, rfl⟩ := h
    refine ih ⟨(F i).preimage ((StableSystem.iso A i (hA.trans hi)).hom ≫ g ≫
      (StableSystem.iso B i (hB.trans hi)).inv), (extendHom_succ _ _ _).trans (congrArg _ ?_)⟩
    rw [Functor.map_preimage, Category.assoc, Category.assoc, Iso.inv_hom_id, Iso.inv_hom_id_assoc,
      Category.comp_id]

/-- The isomorphism of systems that extends an isomorphism at a level where both are stable. -/
def extendIso {A B : StableSystemCat R F} {n : ℕ} (hA : StableSystem.start A ≤ n)
    (hB : StableSystem.start B ≤ n) (e : StableSystem.obj A n ≅ StableSystem.obj B n) : A ≅ B where
  hom := extendHom hA hB e.hom
  inv := extendHom hB hA e.inv
  hom_inv_id := by rw [extendHom_comp, Iso.hom_inv_id, extendHom_id]
  inv_hom_id := by rw [extendHom_comp, Iso.inv_hom_id, extendHom_id]

/-- A square of maps at a level gives a square of systems. -/
theorem extendHom_comm {A B A' B' : StableSystemCat R F} {n : ℕ} (hA : StableSystem.start A ≤ n)
    (hB : StableSystem.start B ≤ n) (hA' : StableSystem.start A' ≤ n)
    (hB' : StableSystem.start B' ≤ n) {g : StableSystem.obj A n ⟶ StableSystem.obj B n}
    {g' : StableSystem.obj A' n ⟶ StableSystem.obj B' n}
    {e : StableSystem.obj A n ⟶ StableSystem.obj A' n}
    {e' : StableSystem.obj B n ⟶ StableSystem.obj B' n} (h : g ≫ e' = e ≫ g') :
    extendHom (R := R) hA hB g ≫ extendHom hB hB' e' =
      extendHom hA hA' e ≫ extendHom hA' hB' g' := by
  rw [extendHom_comp, extendHom_comp, h]

section Lift

omit [∀ n, Preadditive (C n)] [∀ n, Linear R (C n)] [∀ n, (F n).Additive] [∀ n, (F n).Linear R]

variable {D : Type u'} [Category.{v'} D] {G : ∀ n, C n ⥤ D} (θ : ∀ n, G n ≅ F n ⋙ G (n + 1))

/-- The values of a compatible family of functors at the members of a system are isomorphic. -/
def valueIso (A : StableSystem F) {n : ℕ} (hn : A.start ≤ n) :
    (G A.start).obj (A.obj A.start) ≅ (G n).obj (A.obj n) :=
  Nat.leRec (motive := fun n _ => (G A.start).obj (A.obj A.start) ≅ (G n).obj (A.obj n))
    (Iso.refl _) (fun n hn e => e ≪≫ (θ n).app (A.obj n) ≪≫ (G (n + 1)).mapIso (A.iso n hn)) hn

theorem valueIso_self (A : StableSystem F) : valueIso θ A le_rfl = Iso.refl _ :=
  Nat.leRec_self _ _

theorem valueIso_succ (A : StableSystem F) {n : ℕ} (hn : A.start ≤ n) (hn' : A.start ≤ n + 1) :
    valueIso θ A hn' =
      valueIso θ A hn ≪≫ (θ n).app (A.obj n) ≪≫ (G (n + 1)).mapIso (A.iso n hn) :=
  Nat.leRec_succ _ _ hn

/-- The value of a map of members. -/
def valueMap {A B : StableSystem F} {n : ℕ} (hA : A.start ≤ n) (hB : B.start ≤ n)
    (g : A.obj n ⟶ B.obj n) :
    (G A.start).obj (A.obj A.start) ⟶ (G B.start).obj (B.obj B.start) :=
  (valueIso θ A hA).hom ≫ (G n).map g ≫ (valueIso θ B hB).inv

theorem valueMap_succ {A B : StableSystem F} {n : ℕ} (hA : A.start ≤ n) (hB : B.start ≤ n)
    (hA' : A.start ≤ n + 1) (hB' : B.start ≤ n + 1)
    {g : A.obj n ⟶ B.obj n} {g' : A.obj (n + 1) ⟶ B.obj (n + 1)}
    (h : (F n).map g ≫ (B.iso n hB).hom = (A.iso n hA).hom ≫ g') :
    valueMap θ hA' hB' g' = valueMap θ hA hB g := by
  have h' := congrArg (G (n + 1)).map h
  rw [Functor.map_comp, Functor.map_comp] at h'
  have h'' := (θ n).hom.naturality g
  simp only [valueMap, valueIso_succ θ _ hA, valueIso_succ θ _ hB, Iso.trans_hom, Iso.trans_inv,
    Iso.app_hom, Iso.app_inv, Functor.mapIso_hom, Functor.mapIso_inv, Category.assoc]
  rw [← reassoc_of% h', ← reassoc_of% h'']
  simp

theorem valueMap_conj {A B : StableSystem F} {n : ℕ} (hA : A.start ≤ n) (hB : B.start ≤ n)
    {X Y : C n} (e : A.obj n ≅ X) (e' : B.obj n ≅ Y) (f : X ⟶ Y) :
    valueMap θ hA hB (e.hom ≫ f ≫ e'.inv) ≫ (valueIso θ B hB ≪≫ (G n).mapIso e').hom =
      (valueIso θ A hA ≪≫ (G n).mapIso e).hom ≫ (G n).map f := by
  simp [valueMap]

theorem valueIso_comm {A B : StableSystem F} {n : ℕ} (hA : A.start ≤ n) (hA' : A.start ≤ n + 1)
    (hB' : B.start ≤ n + 1) {X : C n} (e : A.obj n ≅ X) (e' : B.obj (n + 1) ≅ (F n).obj X) :
    (valueIso θ A hA ≪≫ (G n).mapIso e).hom ≫ (θ n).hom.app X =
      valueMap θ hA' hB' ((A.iso n hA).symm ≪≫ (F n).mapIso e ≪≫ e'.symm).hom ≫
        (valueIso θ B hB' ≪≫ (G (n + 1)).mapIso e').hom := by
  simp only [valueMap, valueIso_succ θ _ hA]
  simp

/-- The values of a compatible family of maps are the same at all levels. -/
theorem valueMap_eq_of_le {A B : StableSystem F} {n : ℕ} {f : ∀ i, A.obj i ⟶ B.obj i}
    (hf : A.CompatibleFrom B n f) (hA : A.start ≤ n) (hB : B.start ≤ n) {i : ℕ} (hi : n ≤ i) :
    valueMap θ (hA.trans hi) (hB.trans hi) (f i) = valueMap θ hA hB (f n) := by
  induction i, hi using Nat.le_induction with
  | base => rfl
  | succ i hi ih => exact (valueMap_succ θ _ _ _ _ (hf i hi _ _)).trans ih

end Lift

section Lift

variable {D : Type u'} [Category.{v'} D] {G : ∀ n, C n ⥤ D} (θ : ∀ n, G n ≅ F n ⋙ G (n + 1))

/-- Maps at two levels that extend to the same map of systems have the same value. -/
theorem valueMap_eq {A B : StableSystemCat R F} {n i : ℕ} (hA : StableSystem.start A ≤ n)
    (hB : StableSystem.start B ≤ n) (hA' : StableSystem.start A ≤ i)
    (hB' : StableSystem.start B ≤ i) {g : StableSystem.obj A n ⟶ StableSystem.obj B n}
    {g' : StableSystem.obj A i ⟶ StableSystem.obj B i}
    (h : extendHom (R := R) hA hB g = extendHom hA' hB' g') :
    valueMap θ hA hB g = valueMap θ hA' hB' g' := by
  obtain ⟨f, rfl, hf⟩ := exists_germ_extend (R := R) hA hB g
  obtain ⟨f', rfl, hf'⟩ := exists_germ_extend (R := R) hA' hB' g'
  rw [← germ_eq_extendHom hA hB hf, ← germ_eq_extendHom hA' hB' hf'] at h
  obtain ⟨m, hm⟩ := Hom.mk_eq_mk.1 h
  have hn : n ≤ max m (max n i) := (le_max_left _ _).trans (le_max_right _ _)
  have hi : i ≤ max m (max n i) := (le_max_right _ _).trans (le_max_right _ _)
  rw [← valueMap_eq_of_le θ hf hA hB hn, ← valueMap_eq_of_le θ hf' hA' hB' hi,
    hm _ (le_max_left _ _)]

omit [∀ n, Preadditive (C n)] [∀ n, Linear R (C n)] [∀ n, (F n).Additive]
  [∀ n, (F n).Linear R] in
theorem valueMap_comp {A B E : StableSystem F} {n : ℕ} (hA : A.start ≤ n) (hB : B.start ≤ n)
    (hE : E.start ≤ n) (g : A.obj n ⟶ B.obj n) (g' : B.obj n ⟶ E.obj n) :
    valueMap θ hA hE (g ≫ g') = valueMap θ hA hB g ≫ valueMap θ hB hE g' := by
  simp [valueMap]

/-- Every map of systems extends a map at some level. -/
theorem exists_level {A B E : StableSystemCat R F} (f : A ⟶ B) (f' : B ⟶ E) :
    ∃ (n : ℕ) (hA : StableSystem.start A ≤ n) (hB : StableSystem.start B ≤ n)
      (hE : StableSystem.start E ≤ n) (g : StableSystem.obj A n ⟶ StableSystem.obj B n)
      (g' : StableSystem.obj B n ⟶ StableSystem.obj E n),
      f = extendHom hA hB g ∧ f' = extendHom hB hE g' := by
  obtain ⟨m, hm⟩ := exists_eq_extendHom f
  obtain ⟨m', hm'⟩ := exists_eq_extendHom f'
  let n := m + m' + StableSystem.start A + StableSystem.start B + StableSystem.start E
  have hA : StableSystem.start A ≤ n := by omega
  have hB : StableSystem.start B ≤ n := by omega
  have hE : StableSystem.start E ≤ n := by omega
  obtain ⟨g, hg⟩ := hm n (by omega) hA hB
  obtain ⟨g', hg'⟩ := hm' n (by omega) hB hE
  exact ⟨n, hA, hB, hE, g, g', hg, hg'⟩

theorem exists_liftMap {A B : StableSystemCat R F} (f : A ⟶ B) :
    ∃ t, ∀ (n : ℕ) (hA : StableSystem.start A ≤ n) (hB : StableSystem.start B ≤ n) (g),
      f = extendHom hA hB g → t = valueMap θ hA hB g := by
  obtain ⟨n, hA, hB, -, g, -, rfl, -⟩ := exists_level f (𝟙 B)
  exact ⟨_, fun i hA' hB' g' h => valueMap_eq θ hA hB hA' hB' h⟩

/-- The functor on stable systems given by a compatible family of functors on the levels. -/
def lift : StableSystemCat R F ⥤ D where
  obj A := (G (StableSystem.start A)).obj (StableSystem.obj A (StableSystem.start A))
  map f := (exists_liftMap θ f).choose
  map_id A := ((exists_liftMap θ (𝟙 A)).choose_spec _ le_rfl le_rfl (𝟙 _)
    (extendHom_id le_rfl).symm).trans (by simp [valueMap])
  map_comp {A B E} f f' := by
    obtain ⟨n, hA, hB, hE, g, g', hg, hg'⟩ := exists_level f f'
    rw [(exists_liftMap θ f).choose_spec n hA hB g hg,
      (exists_liftMap θ f').choose_spec n hB hE g' hg']
    exact ((exists_liftMap θ (f ≫ f')).choose_spec n hA hE (g ≫ g')
      (by rw [hg, hg', extendHom_comp])).trans (valueMap_comp θ hA hB hE g g')

theorem lift_map_extendHom {A B : StableSystemCat R F} {n : ℕ} (hA : StableSystem.start A ≤ n)
    (hB : StableSystem.start B ≤ n) (g : StableSystem.obj A n ⟶ StableSystem.obj B n) :
    (lift θ).map (extendHom (R := R) hA hB g) = valueMap θ hA hB g :=
  (exists_liftMap θ _).choose_spec n hA hB g rfl

/-- The value of the functor on a system, read at a level where it is stable. -/
def liftObjIso (A : StableSystemCat R F) {n : ℕ} (hn : StableSystem.start A ≤ n) :
    (lift θ).obj A ≅ (G n).obj (StableSystem.obj A n) :=
  valueIso θ A hn

end Lift

variable [∀ n, Nonempty (C n)]

variable (R F) in
/-- The system of the images of an object of a level at the higher ones. -/
def spreadSystem (n : ℕ) (X : C n) : StableSystemCat R F :=
  { obj := fun m => if h : n ≤ m then
      Nat.leRec (motive := fun m _ => C m) X (fun m _ Y => (F m).obj Y) h else Classical.arbitrary _
    start := n
    iso := fun m h => eqToIso (by
      rw [dif_pos h, dif_pos (h.trans m.le_succ), Nat.leRec_succ _ _ h]) : StableSystem F }

variable (R F) in
theorem start_spreadSystem_le (n : ℕ) (X : C n) :
    StableSystem.start (spreadSystem R F n X) ≤ n :=
  le_refl n

variable (R F) in
/-- The member of the system at the level itself. -/
def spreadSystemIso (n : ℕ) (X : C n) : StableSystem.obj (spreadSystem R F n X) n ≅ X :=
  eqToIso (by simp [spreadSystem])

variable (R F) in
/-- The functor from a level to the colimit. -/
def ofLevel (n : ℕ) : C n ⥤ StableSystemCat R F where
  obj X := spreadSystem R F n X
  map {X Y} f := extendHom (start_spreadSystem_le R F n X) (start_spreadSystem_le R F n Y)
    ((spreadSystemIso R F n X).hom ≫ f ≫ (spreadSystemIso R F n Y).inv)
  map_id X := by
    rw [Category.id_comp, Iso.hom_inv_id, extendHom_id]
  map_comp f g := by
    rw [extendHom_comp]
    simp

/-- Along full functors the functor from a level is full. -/
instance [∀ n, (F n).Full] (n : ℕ) : (ofLevel R F n).Full where
  map_surjective {X Y} f := by
    obtain ⟨g, rfl⟩ := extendHom_surjective (R := R) (start_spreadSystem_le R F n X)
      (start_spreadSystem_le R F n Y) f
    exact ⟨(spreadSystemIso R F n X).inv ≫ g ≫ (spreadSystemIso R F n Y).hom,
      congrArg (extendHom _ _) (by simp)⟩

/-- Along faithful functors the functor from a level is faithful. -/
instance [∀ n, (F n).Faithful] (n : ℕ) : (ofLevel R F n).Faithful where
  map_injective {X Y} f g h := by
    have h' := extendHom_injective (R := R) (start_spreadSystem_le R F n X)
      (start_spreadSystem_le R F n Y) h
    simpa using h'

/-- A system comes from each of its members at the levels where it is stable. -/
def ofLevelObjIso (A : StableSystemCat R F) {n : ℕ} (hn : StableSystem.start A ≤ n) :
    (ofLevel R F n).obj (StableSystem.obj A n) ≅ A :=
  extendIso (start_spreadSystem_le R F n _) hn (spreadSystemIso R F n _)

/-- The functor from a level takes the member of a map of systems to the map. -/
theorem ofLevel_map_ofLevelObjIso {A B : StableSystemCat R F} {n : ℕ}
    (hA : StableSystem.start A ≤ n) (hB : StableSystem.start B ≤ n)
    (g : StableSystem.obj A n ⟶ StableSystem.obj B n) :
    (ofLevel R F n).map g ≫ (ofLevelObjIso B hB).hom =
      (ofLevelObjIso A hA).hom ≫ extendHom hA hB g :=
  extendHom_comm (F := F) _ _ _ _ (((Category.assoc _ _ _).trans (congrArg _
    ((Category.assoc _ _ _).trans ((congrArg _ (Iso.inv_hom_id _)).trans (Category.comp_id _))))))

variable (R F) in
/-- The functors from the levels are compatible. -/
def ofLevelIso (n : ℕ) : ofLevel R F n ≅ F n ⋙ ofLevel R F (n + 1) :=
  NatIso.ofComponents (fun X => extendIso n.le_succ (start_spreadSystem_le R F (n + 1) _)
    ((StableSystem.iso (spreadSystem R F n X) n le_rfl).symm ≪≫
        (F n).mapIso (spreadSystemIso R F n X) ≪≫ (spreadSystemIso R F (n + 1) _).symm))
    fun {X Y} f => (congrArg (· ≫ _) (extendHom_succ _ _ _)).trans
      (extendHom_comm _ _ _ _ (by simp [ofLevel]))

/-- The member at the next level gives the same isomorphism. -/
theorem ofLevelObjIso_succ (A : StableSystemCat R F) {n : ℕ} (hn : StableSystem.start A ≤ n)
    (hn' : StableSystem.start A ≤ n + 1) :
    (ofLevelObjIso A hn).hom = (ofLevelIso R F n).hom.app (StableSystem.obj A n) ≫
      (ofLevel R F (n + 1)).map (StableSystem.iso A n hn).hom ≫ (ofLevelObjIso A hn').hom := by
  refine (extendHom_succ _ _ _).trans ?_
  refine Eq.trans ?_ (congrArg (_ ≫ ·) (extendHom_comp (R := R) (F := F) _ _ _ _ _).symm)
  refine Eq.trans ?_ (extendHom_comp (R := R) (F := F) _ _ _ _ _).symm
  exact congrArg _ (hom_comp_comp
    (StableSystem.iso (spreadSystem R F n (StableSystem.obj A n)) n le_rfl).symm
    ((F n).mapIso (spreadSystemIso R F n _)) (spreadSystemIso R F (n + 1) _)
    (StableSystem.iso A n hn).hom (spreadSystemIso R F (n + 1) _))

/-- A system that comes from a level comes from its member there. -/
theorem ofLevelObjIso_ofLevel {n : ℕ} (X : C n) :
    (ofLevelObjIso ((ofLevel R F n).obj X) (start_spreadSystem_le R F n X)).hom =
      (ofLevel R F n).map (spreadSystemIso R F n X).hom :=
  congrArg (extendHom _ _) (by simp [ofLevel])

section NatTrans

variable {D : Type u'} [Category.{v'} D] {L L' : StableSystemCat R F ⥤ D}
  (τ : ∀ n, ofLevel R F n ⋙ L ⟶ ofLevel R F n ⋙ L')

/-- The component of the transformation at a system, read at a level. -/
def componentAt (A : StableSystemCat R F) {n : ℕ} (hn : StableSystem.start A ≤ n) :
    L.obj A ⟶ L'.obj A :=
  L.map (ofLevelObjIso A hn).inv ≫ (τ n).app (StableSystem.obj A n) ≫
    L'.map (ofLevelObjIso A hn).hom

theorem map_componentAt (A : StableSystemCat R F) {n : ℕ} (hn : StableSystem.start A ≤ n) :
    L.map (ofLevelObjIso A hn).hom ≫ componentAt τ A hn =
      (τ n).app (StableSystem.obj A n) ≫ L'.map (ofLevelObjIso A hn).hom := by
  rw [componentAt, ← L.map_comp_assoc, Iso.hom_inv_id, L.map_id, Category.id_comp]

theorem componentAt_naturality {A B : StableSystemCat R F} {n : ℕ} (hA : StableSystem.start A ≤ n)
    (hB : StableSystem.start B ≤ n) (g : StableSystem.obj A n ⟶ StableSystem.obj B n) :
    L.map (extendHom hA hB g) ≫ componentAt τ B hB =
      componentAt τ A hA ≫ L'.map (extendHom hA hB g) := by
  have h := ofLevel_map_ofLevelObjIso (R := R) hA hB g
  have h' : extendHom (R := R) hA hB g ≫ (ofLevelObjIso B hB).inv =
      (ofLevelObjIso A hA).inv ≫ (ofLevel R F n).map g := by
    rw [Iso.comp_inv_eq, Category.assoc, h, Iso.inv_hom_id_assoc]
  have hτ : L.map ((ofLevel R F n).map g) ≫ (τ n).app _ = (τ n).app _ ≫ L'.map _ :=
    (τ n).naturality g
  simp only [componentAt, Category.assoc, ← Functor.map_comp_assoc, h']
  rw [Functor.map_comp_assoc, reassoc_of% hτ, ← L'.map_comp, ← L'.map_comp, h]

/-- The compatibility of a family of transformations with the functors between the levels. -/
def IsCompatible : Prop :=
  ∀ n X, (τ n).app X ≫ L'.map ((ofLevelIso R F n).hom.app X) =
    L.map ((ofLevelIso R F n).hom.app X) ≫ (τ (n + 1)).app ((F n).obj X)

variable {τ}

theorem IsCompatible.componentAt_succ (hτ : IsCompatible τ) (A : StableSystemCat R F) {n : ℕ}
    (hn : StableSystem.start A ≤ n) (hn' : StableSystem.start A ≤ n + 1) :
    componentAt τ A hn' = componentAt τ A hn := by
  have hτ' : L.map ((ofLevel R F (n + 1)).map _) ≫ (τ (n + 1)).app _ =
      (τ (n + 1)).app _ ≫ L'.map _ := (τ (n + 1)).naturality (StableSystem.iso A n hn).hom
  rw [← cancel_epi (L.map (ofLevelObjIso A hn).hom), map_componentAt, ofLevelObjIso_succ A hn hn',
    L.map_comp, L.map_comp, Category.assoc, Category.assoc, map_componentAt, reassoc_of% hτ',
    ← reassoc_of% hτ n, L'.map_comp, L'.map_comp]

theorem IsCompatible.componentAt_eq (hτ : IsCompatible τ) (A : StableSystemCat R F) {n : ℕ}
    (hn : StableSystem.start A ≤ n) : componentAt τ A hn = componentAt τ A le_rfl := by
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih => exact (hτ.componentAt_succ A hn _).trans ih

/-- **Natural transformations of functors on stable systems are the compatible families of
natural transformations on the levels.** -/
theorem existsUnique_natTrans (hτ : IsCompatible τ) :
    ∃! t : L ⟶ L', ∀ n X, t.app ((ofLevel R F n).obj X) = (τ n).app X := by
  refine ⟨{ app := fun A => componentAt τ A le_rfl, naturality := fun A B f => ?_ },
    fun n X => ?_, fun t ht => ?_⟩
  · obtain ⟨n, hA, hB, -, g, -, rfl, -⟩ := exists_level f (𝟙 B)
    rw [← hτ.componentAt_eq A hA, ← hτ.componentAt_eq B hB, componentAt_naturality]
  · refine (hτ.componentAt_eq _ (start_spreadSystem_le R F n X)).symm.trans ?_
    refine (cancel_epi (L.map (ofLevelObjIso ((ofLevel R F n).obj X)
      (start_spreadSystem_le R F n X)).hom)).1 ((map_componentAt τ _ _).trans ?_)
    rw [ofLevelObjIso_ofLevel]
    exact ((τ n).naturality (spreadSystemIso R F n X).hom).symm
  · ext A
    have h := map_componentAt τ A le_rfl
    rw [← ht] at h
    exact ((cancel_epi _).1 (h.trans (t.naturality _).symm)).symm

end NatTrans

section Lift

variable {D : Type u'} [Category.{v'} D] {G : ∀ n, C n ⥤ D} (θ : ∀ n, G n ≅ F n ⋙ G (n + 1))

/-- The functor given by a compatible family restricts to its members on the levels. -/
def ofLevelLift (n : ℕ) : ofLevel R F n ⋙ lift θ ≅ G n :=
  NatIso.ofComponents (fun X => liftObjIso θ (spreadSystem R F n X)
    (start_spreadSystem_le R F n X) ≪≫ (G n).mapIso (spreadSystemIso R F n X)) fun f =>
      (congrArg (· ≫ _) (lift_map_extendHom θ _ _ _)).trans (valueMap_conj θ _ _ _ _ f)

/-- The restrictions to the levels are compatible. -/
theorem ofLevelLift_comm (n : ℕ) (X : C n) :
    (ofLevelLift (R := R) θ n).hom.app X ≫ (θ n).hom.app X =
      (lift θ).map ((ofLevelIso R F n).hom.app X) ≫ (ofLevelLift (R := R) θ (n + 1)).hom.app _ :=
  (valueIso_comm θ _ _ _ _ _).trans (congrArg (· ≫ _) (lift_map_extendHom (R := R) θ _ _ _).symm)

/-- **The functor given by a compatible family is unique up to one isomorphism.** -/
theorem existsUnique_iso_lift {L : StableSystemCat R F ⥤ D} (e : ∀ n, ofLevel R F n ⋙ L ≅ G n)
    (he : ∀ n X, (e n).hom.app X ≫ (θ n).hom.app X =
      L.map ((ofLevelIso R F n).hom.app X) ≫ (e (n + 1)).hom.app _) :
    ∃! t : L ≅ lift θ, ∀ n X,
      t.hom.app ((ofLevel R F n).obj X) ≫ (ofLevelLift θ n).hom.app X = (e n).hom.app X := by
  have hτ : IsCompatible fun n => (e n).hom ≫ (ofLevelLift (R := R) θ n).inv := fun n X => by
    have h : ((ofLevelLift (R := R) θ n).app X).inv ≫ (lift θ).map ((ofLevelIso R F n).hom.app X) =
        (θ n).hom.app X ≫ ((ofLevelLift (R := R) θ (n + 1)).app _).inv := by
      rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
      exact (ofLevelLift_comm θ n X).symm
    refine (Category.assoc _ _ _).trans ((congrArg _ h).trans ?_)
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (he n X)).trans
      (Category.assoc _ _ _))
  obtain ⟨t, ht, htu⟩ := existsUnique_natTrans hτ
  have : ∀ A, IsIso (t.app A) := fun A => by
    have h := t.naturality (ofLevelObjIso A le_rfl).hom
    have h' : IsIso (t.app ((ofLevel R F (StableSystem.start A)).obj
        (StableSystem.obj A (StableSystem.start A)))) := by
      rw [ht]
      infer_instance
    have : IsIso (L.map (ofLevelObjIso A le_rfl).hom ≫ t.app A) := by
      rw [h]
      infer_instance
    exact IsIso.of_isIso_comp_left (L.map (ofLevelObjIso A le_rfl).hom) _
  have : IsIso t := NatIso.isIso_of_isIso_app t
  refine ⟨asIso t, fun n X => ?_, fun s hs => Iso.ext (htu _ fun n X => ?_)⟩
  · rw [asIso_hom, ht]
    simp
  · have h := hs n X
    rw [NatTrans.comp_app, ← h]
    simp

end Lift

end CategoryTheory.StableSystemCat

end
