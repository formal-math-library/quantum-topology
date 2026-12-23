import Canon.Lemmas.StatementNotions.EtaleCohomology.Resolution.BaseChange
import Canon.Lemmas.StatementNotions.EtaleCohomology.Resolution.Extension

/-!
# Natural retractions of extended functors

Let `F` be a functor on algebras of finite type over `k` and `A → B` a flat map of algebras of
finite type. Natural maps `F(E ⊗[A] B) → F(E)`, for the `A`-algebras `E` of finite type, extend to
all `A`-algebras.
-/

universe u

open CategoryTheory TensorProduct

namespace StatementNotions.EtaleCohomology

section

variable (A : Type u) [CommRing A] {E : Type u} [CommRing E] [Algebra A E] (B : Type u) [CommRing B]
  [Algebra A B]

/-- The base change of the inclusion of a subalgebra. -/
noncomputable abbrev tensorVal (S : Subalgebra A E) : S ⊗[A] B →ₐ[A] E ⊗[A] B :=
  Algebra.TensorProduct.map S.val (AlgHom.id A B)

variable {A} in
lemma range_tensorVal_mono {S S' : Subalgebra A E} (h : S ≤ S') :
    (tensorVal A B S).range ≤ (tensorVal A B S').range := by
  have : tensorVal A B S = (tensorVal A B S').comp
      (Algebra.TensorProduct.map (Subalgebra.inclusion h) (AlgHom.id A B)) :=
    Algebra.TensorProduct.ext' fun _ _ ↦ rfl
  rw [this]
  exact AlgHom.range_comp_le_range _ _

lemma exists_mem_range_tensorVal (z : E ⊗[A] B) :
    ∃ S : Subalgebra A E, S.FG ∧ z ∈ (tensorVal A B S).range := by
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨⊥, Subalgebra.fg_bot, zero_mem _⟩
  | tmul e b =>
    exact ⟨Algebra.adjoin A {e}, ⟨{e}, by simp⟩, ⟨⟨e, Algebra.subset_adjoin rfl⟩ ⊗ₜ b, rfl⟩⟩
  | add x y hx hy =>
    obtain ⟨S, hS, hx⟩ := hx
    obtain ⟨S', hS', hy⟩ := hy
    exact ⟨S ⊔ S', hS.sup hS', add_mem (range_tensorVal_mono B le_sup_left hx)
      (range_tensorVal_mono B le_sup_right hy)⟩

lemma injective_tensorVal [Module.Flat A B] (S : Subalgebra A E) :
    Function.Injective (tensorVal A B S) :=
  Module.Flat.rTensor_preserves_injective_linearMap (M := B) S.val.toLinearMap Subtype.val_injective

variable {k : Type u} [CommRing k] [Algebra k A] [Algebra k E] [IsScalarTower k A E]

/-- A homomorphism from an algebra of finite type to `E ⊗[A] B` comes from a subalgebra of `E` of
finite type. -/
lemma exists_comp_eq_tensorVal [Module.Flat A B] {T : Type u} [CommRing T] [Algebra k T]
    [Algebra.FiniteType k T] (φ : T →ₐ[k] E ⊗[A] B) {S₀ : Subalgebra A E} (h₀ : S₀.FG) :
    ∃ (S : Subalgebra A E) (φ₀ : T →ₐ[k] S ⊗[A] B), S₀ ≤ S ∧ S.FG ∧
      ((tensorVal A B S).restrictScalars k).comp φ₀ = φ := by
  classical
  obtain ⟨t, ht⟩ : (⊤ : Subalgebra k T).FG := Algebra.FiniteType.out
  obtain ⟨S, hS, hS', h⟩ : ∃ S : Subalgebra A E, S₀ ≤ S ∧ S.FG ∧
      ∀ x ∈ t, φ x ∈ (tensorVal A B S).range := by
    clear ht
    induction t using Finset.induction_on with
    | empty => exact ⟨S₀, le_rfl, h₀, by simp⟩
    | insert a s _ ih =>
      obtain ⟨S, hS, hS', h⟩ := ih
      obtain ⟨S', h1, h2⟩ := exists_mem_range_tensorVal A B (φ a)
      refine ⟨S ⊔ S', hS.trans le_sup_left, hS'.sup h1, fun x hx ↦ ?_⟩
      obtain rfl | hx := Finset.mem_insert.1 hx
      · exact range_tensorVal_mono B le_sup_right h2
      · exact range_tensorVal_mono B le_sup_left (h x hx)
  have h1 (x : T) : φ x ∈ ((tensorVal A B S).restrictScalars k).range := by
    have : (⊤ : Subalgebra k T) ≤ ((tensorVal A B S).restrictScalars k).range.comap φ :=
      ht ▸ Algebra.adjoin_le h
    exact this trivial
  refine ⟨S, (AlgEquiv.ofInjective ((tensorVal A B S).restrictScalars k)
    (injective_tensorVal A B S)).symm.toAlgHom.comp (φ.codRestrict _ h1), hS, hS', ?_⟩
  ext x
  exact congr_arg Subtype.val ((AlgEquiv.ofInjective ((tensorVal A B S).restrictScalars k)
    (injective_tensorVal A B S)).apply_symm_apply ⟨φ x, h1 x⟩)

end

section

variable {k : Type u} [CommRing k] {F : FGAlgCat.{u} k ⥤ AddCommGrpCat.{u}} {A : Type u}
  [CommRing A] [Algebra k A] (B : Type u) [CommRing B] [Algebra A B] [Algebra.FiniteType A B]

/-- The base change of a homomorphism of `A`-algebras, as a homomorphism of `k`-algebras. -/
noncomputable abbrev tensorMap {E E' : Type u} [CommRing E] [CommRing E'] [Algebra k E]
    [Algebra k E'] [Algebra A E] [Algebra A E'] [IsScalarTower k A E] [IsScalarTower k A E']
    (f : E →ₐ[A] E') : E ⊗[A] B →ₐ[k] E' ⊗[A] B :=
  (Algebra.TensorProduct.map f (AlgHom.id A B)).restrictScalars k

variable {B}
  (ρ : ∀ (S : Type u) [CommRing S] [Algebra k S] [Algebra A S] [IsScalarTower k A S]
    [Algebra.FiniteType k S], F.obj (FGAlgCat.of k (S ⊗[A] B)) →+ F.obj (FGAlgCat.of k S))

/-- The relation between the values of the extension that the maps `ρ` define. -/
def IsImage (E : Type u) [CommRing E] [Algebra k E] [Algebra A E] [IsScalarTower k A E]
    (x : (extension F).obj (.of k (E ⊗[A] B))) (y : (extension F).obj (.of k E)) : Prop :=
  ∃ (S : Type u) (_ : CommRing S) (_ : Algebra k S) (_ : Algebra A S) (_ : IsScalarTower k A S)
    (_ : Algebra.FiniteType k S) (ψ : S →ₐ[A] E) (s : F.obj (FGAlgCat.of k (S ⊗[A] B))),
    extension.mk F (tensorMap B ψ) s = x ∧ extension.mk F (ψ.restrictScalars k) (ρ S s) = y

variable {ρ} (hρ : ∀ (S S' : Type u) [CommRing S] [Algebra k S] [Algebra A S] [IsScalarTower k A S]
    [Algebra.FiniteType k S] [CommRing S'] [Algebra k S'] [Algebra A S'] [IsScalarTower k A S']
    [Algebra.FiniteType k S'] (f : S →ₐ[A] S') (x : F.obj (FGAlgCat.of k (S ⊗[A] B))),
    F.map (FGAlgCat.ofHom (f.restrictScalars k)) (ρ S x) =
      ρ S' (F.map (FGAlgCat.ofHom (tensorMap B f)) x))
  {E E' : Type u} [CommRing E] [Algebra k E] [Algebra A E] [IsScalarTower k A E]
  [CommRing E'] [Algebra k E'] [Algebra A E'] [IsScalarTower k A E']

variable (ρ) in
lemma IsImage.intro {S : Type u} [CommRing S] [Algebra k S] [Algebra A S] [IsScalarTower k A S]
    [Algebra.FiniteType k S] (ψ : S →ₐ[A] E) (s : F.obj (FGAlgCat.of k (S ⊗[A] B))) :
    IsImage ρ E (extension.mk F (tensorMap B ψ) s)
      (extension.mk F (ψ.restrictScalars k) (ρ S s)) :=
  ⟨S, _, _, _, inferInstance, inferInstance, ψ, s, rfl, rfl⟩

omit [Algebra.FiniteType A B] in
lemma tensorMap_comp {E'' : Type u} [CommRing E''] [Algebra k E''] [Algebra A E'']
    [IsScalarTower k A E''] (g : E' →ₐ[A] E'') (f : E →ₐ[A] E') :
    tensorMap (k := k) B (g.comp f) = (tensorMap B g).comp (tensorMap B f) :=
  congr_arg (AlgHom.restrictScalars k) (Algebra.TensorProduct.ext' fun _ _ ↦ rfl :
    Algebra.TensorProduct.map (g.comp f) (AlgHom.id A B) =
      (Algebra.TensorProduct.map g (AlgHom.id A B)).comp
        (Algebra.TensorProduct.map f (AlgHom.id A B)))

lemma IsImage.map {x y} (h : IsImage ρ E x y) (f : E →ₐ[A] E') :
    IsImage ρ E' ((extension F).map (CommAlgCat.ofHom (tensorMap B f)) x)
      ((extension F).map (CommAlgCat.ofHom (f.restrictScalars k)) y) := by
  obtain ⟨S, _, _, _, _, _, ψ, s, rfl, rfl⟩ := h
  have h1 := IsImage.intro ρ (f.comp ψ) s
  rw [tensorMap_comp] at h1
  rw [extension.map_mk, extension.map_mk]
  exact h1

include hρ in
lemma mk_tensorMap {S S' : Type u} [CommRing S] [Algebra k S] [Algebra A S] [IsScalarTower k A S]
    [Algebra.FiniteType k S] [CommRing S'] [Algebra k S'] [Algebra A S'] [IsScalarTower k A S']
    [Algebra.FiniteType k S'] (g : S →ₐ[A] S') (ψ : S' →ₐ[A] E)
    (s : F.obj (FGAlgCat.of k (S ⊗[A] B))) :
    extension.mk F (tensorMap B ψ) (F.map (FGAlgCat.ofHom (tensorMap B g)) s) =
        extension.mk F (tensorMap B (ψ.comp g)) s ∧
      extension.mk F (ψ.restrictScalars k) (ρ S' (F.map (FGAlgCat.ofHom (tensorMap B g)) s)) =
        extension.mk F ((ψ.comp g).restrictScalars k) (ρ S s) := by
  rw [← hρ, extension.mk_map, extension.mk_map, tensorMap_comp]
  exact ⟨rfl, rfl⟩

include hρ in
lemma IsImage.exists_common {x y x' y'} (h : IsImage ρ E x y) (h' : IsImage ρ E x' y') :
    ∃ (S : Type u) (_ : CommRing S) (_ : Algebra k S) (_ : Algebra A S) (_ : IsScalarTower k A S)
      (_ : Algebra.FiniteType k S) (ψ : S →ₐ[A] E) (s s' : F.obj (FGAlgCat.of k (S ⊗[A] B))),
      (extension.mk F (tensorMap B ψ) s = x ∧ extension.mk F (ψ.restrictScalars k) (ρ S s) = y) ∧
        extension.mk F (tensorMap B ψ) s' = x' ∧
          extension.mk F (ψ.restrictScalars k) (ρ S s') = y' := by
  obtain ⟨S, _, _, _, _, _, ψ, s, rfl, rfl⟩ := h
  obtain ⟨S', _, _, _, _, _, ψ', s', rfl, rfl⟩ := h'
  have : Algebra.FiniteType A S' := .of_restrictScalars_finiteType k A S'
  let φ := Algebra.TensorProduct.lift ψ ψ' fun _ _ ↦ .all _ _
  have h1 := mk_tensorMap hρ
    (Algebra.TensorProduct.includeLeft (R := A) (S := A) (A := S) (B := S')) φ s
  have h2 := mk_tensorMap hρ (Algebra.TensorProduct.includeRight (R := A) (A := S) (B := S')) φ s'
  have h3 : φ.comp Algebra.TensorProduct.includeLeft = ψ := by ext; simp [φ]
  have h4 : φ.comp Algebra.TensorProduct.includeRight = ψ' := by ext; simp [φ]
  rw [h3] at h1
  rw [h4] at h2
  exact ⟨S ⊗[A] S', _, _, _, inferInstance, inferInstance, φ, _, _, h1, h2⟩

include hρ in
lemma IsImage.add {x y x' y'} (h : IsImage ρ E x y) (h' : IsImage ρ E x' y') :
    IsImage ρ E (x + x') (y + y') := by
  obtain ⟨S, _, _, _, _, _, ψ, s, s', ⟨rfl, rfl⟩, rfl, rfl⟩ := h.exists_common hρ h'
  rw [← map_add, ← map_add, ← map_add]
  exact .intro ρ ψ (s + s')

include hρ in
lemma IsImage.sub {x y x' y'} (h : IsImage ρ E x y) (h' : IsImage ρ E x' y') :
    IsImage ρ E (x - x') (y - y') := by
  obtain ⟨S, _, _, _, _, _, ψ, s, s', ⟨rfl, rfl⟩, rfl, rfl⟩ := h.exists_common hρ h'
  rw [← map_sub, ← map_sub, ← map_sub]
  exact .intro ρ ψ (s - s')

variable [Algebra.FiniteType k A] [Module.Flat A B]

lemma finiteType_of_fg {S : Subalgebra A E} (hS : S.FG) : Algebra.FiniteType k S :=
  have : Algebra.FiniteType A S := (Subalgebra.fg_iff_finiteType S).1 hS
  .trans (S := A) inferInstance inferInstance

include hρ in
lemma IsImage.eq_zero {y} (h : IsImage ρ E 0 y) : y = 0 := by
  obtain ⟨S, _, _, _, _, _, ψ, s, hs, rfl⟩ := h
  obtain ⟨T, _, _, _, f, φ', h1, h2⟩ := extension.exists_map_eq_zero hs
  have : Algebra.FiniteType A S := .of_restrictScalars_finiteType k A S
  obtain ⟨S', φ₀, h3, h4, h5⟩ := exists_comp_eq_tensorVal A B φ' (S₀ := ψ.range)
    (by rw [← Algebra.map_top]; exact Algebra.FiniteType.out.map ψ)
  have := finiteType_of_fg (k := k) h4
  let g : S →ₐ[A] S' := ψ.codRestrict S' fun x ↦ h3 ⟨x, rfl⟩
  have h6 : S'.val.comp g = ψ := rfl
  have h7 : tensorMap (k := k) B g = φ₀.comp f := by
    refine AlgHom.ext fun x ↦ injective_tensorVal A B S' ?_
    exact (DFunLike.congr_fun (tensorMap_comp S'.val g) x).symm.trans
      ((DFunLike.congr_fun h1 x).symm.trans (DFunLike.congr_fun h5 (f x)).symm)
  have h8 : F.map (FGAlgCat.ofHom (tensorMap B g)) s = 0 := by
    rw [h7]
    refine (ConcreteCategory.congr_hom
      (F.map_comp (FGAlgCat.ofHom f) (FGAlgCat.ofHom φ₀)) s).trans ?_
    exact (congr_arg (F.map (FGAlgCat.ofHom φ₀)) h2).trans (map_zero _)
  have h9 := (mk_tensorMap hρ g S'.val s).2
  rw [h8, map_zero, map_zero, h6] at h9
  exact h9.symm

variable (ρ) in
lemma exists_isImage (x : (extension F).obj (.of k (E ⊗[A] B))) : ∃ y, IsImage ρ E x y := by
  obtain ⟨T, _, _, _, φ, t, rfl⟩ := extension.exists_mk x
  obtain ⟨S, φ₀, -, h1, h2⟩ := exists_comp_eq_tensorVal A B φ (S₀ := ⊥) Subalgebra.fg_bot
  have := finiteType_of_fg (k := k) h1
  have h3 := IsImage.intro ρ S.val (F.map (FGAlgCat.ofHom φ₀) t)
  rw [extension.mk_map] at h3
  exact ⟨_, h2 ▸ h3⟩

include hρ in
lemma IsImage.unique {x y y'} (h : IsImage ρ E x y) (h' : IsImage ρ E x y') : y = y' :=
  sub_eq_zero.1 ((sub_self x ▸ h.sub hρ h').eq_zero hρ)

include hρ in
/-- A natural retraction on algebras of finite type extends to all algebras. -/
lemma exists_retraction_extension
    (hρ' : ∀ (S : Type u) [CommRing S] [Algebra k S] [Algebra A S] [IsScalarTower k A S]
      [Algebra.FiniteType k S] (s : F.obj (FGAlgCat.of k S)),
      ρ S (F.map (FGAlgCat.ofHom (Algebra.TensorProduct.includeLeft (S := k))) s) = s) :
    ∃ ρ' : ∀ (E : Type u) [CommRing E] [Algebra k E] [Algebra A E] [IsScalarTower k A E],
        (extension F).obj (.of k (E ⊗[A] B)) →+ (extension F).obj (.of k E),
      (∀ (E : Type u) [CommRing E] [Algebra k E] [Algebra A E] [IsScalarTower k A E]
        (x : (extension F).obj (.of k E)), ρ' E ((extension F).map
          (CommAlgCat.ofHom (Algebra.TensorProduct.includeLeft (S := k))) x) = x) ∧
      ∀ (E E' : Type u) [CommRing E] [Algebra k E] [Algebra A E] [IsScalarTower k A E]
        [CommRing E'] [Algebra k E'] [Algebra A E'] [IsScalarTower k A E'] (f : E →ₐ[A] E')
        (x : (extension F).obj (.of k (E ⊗[A] B))),
        (extension F).map (CommAlgCat.ofHom (f.restrictScalars k)) (ρ' E x) =
          ρ' E' ((extension F).map (CommAlgCat.ofHom (tensorMap B f)) x) := by
  choose r hr using fun (E : Type u) [CommRing E] [Algebra k E] [Algebra A E] [IsScalarTower k A E]
    ↦ exists_isImage ρ (E := E)
  refine ⟨fun E _ _ _ _ ↦ AddMonoidHom.mk' (r E) fun x y ↦
    (hr E (x + y)).unique hρ ((hr E x).add hρ (hr E y)), fun E _ _ _ _ x ↦ ?_,
    fun E E' _ _ _ _ _ _ _ _ f x ↦ ((hr E x).map f).unique hρ (hr E' _)⟩
  refine (hr E _).unique hρ ?_
  obtain ⟨T, _, _, _, φ, t, rfl⟩ := extension.exists_mk x
  have : Algebra.FiniteType k (A ⊗[k] T) := .trans (S := A) inferInstance inferInstance
  let ψ : A ⊗[k] T →ₐ[A] E := Algebra.TensorProduct.lift (Algebra.ofId A E) φ fun _ _ ↦ .all _ _
  have h1 : (ψ.restrictScalars k).comp Algebra.TensorProduct.includeRight = φ := by
    ext
    simp [ψ]
  have h2 : (tensorMap (k := k) B ψ).comp (Algebra.TensorProduct.includeLeft (S := k)) =
      (Algebra.TensorProduct.includeLeft (S := k)).comp (ψ.restrictScalars k) := by
    ext <;> simp
  rw [← h1, ← extension.mk_map, extension.map_mk, ← h2, ← extension.mk_map]
  have h3 := IsImage.intro ρ ψ (F.map (FGAlgCat.ofHom (Algebra.TensorProduct.includeLeft (S := k)))
    (F.map (FGAlgCat.ofHom Algebra.TensorProduct.includeRight) t))
  rw [hρ'] at h3
  exact h3

end

end StatementNotions.EtaleCohomology
