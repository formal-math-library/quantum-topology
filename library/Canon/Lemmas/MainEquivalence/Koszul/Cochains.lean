import Canon.Lemmas.MainEquivalence.Frame.KoszulSymbol.Complex

/-!
# Koszul cohomology in terms of cochains

The cohomology of the Koszul complex of commuting endomorphisms of a module is that of the cochains,
which have a value at each set of endomorphisms.

## Main definitions

* `Koszul.Cohomology`: the cohomology of the cochains in one degree.
* `Koszul.homologyEquiv`: it is the homology of the Koszul complex.
-/

noncomputable section

open CategoryTheory

universe u v

namespace Koszul

variable {n : ℕ} {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- The part of a cochain in one degree. -/
def component (l : ℤ) : Module.End R (Finset (Fin n) → M) :=
  LinearMap.pi fun t => if (t.card : ℤ) = l then LinearMap.proj t else 0

theorem component_apply (l : ℤ) (a : Finset (Fin n) → M) (t : Finset (Fin n)) :
    component (R := R) l a t = if (t.card : ℤ) = l then a t else 0 := by
  simp only [component, LinearMap.pi_apply]
  split_ifs <;> rfl

theorem component_eq_self {l : ℤ} {a : Finset (Fin n) → M} :
    component (R := R) l a = a ↔ ∀ t : Finset (Fin n), (t.card : ℤ) ≠ l → a t = 0 := by
  simp only [funext_iff, component_apply]
  refine forall_congr' fun t => ?_
  split_ifs with h <;> simp [h, eq_comm]

variable (f : Fin n → Module.End R M)

/-- The differential raises degrees by one. -/
theorem deriv_component (l : ℤ) (a : Finset (Fin n) → M) :
    deriv f (component (R := R) l a) = component (R := R) (l + 1) (deriv f a) := by
  funext t
  rw [deriv_apply, component_apply, deriv_apply]
  split_ifs with h
  · refine Finset.sum_congr rfl fun i hi => ?_
    rw [component_apply, if_pos]
    have := Finset.card_erase_add_one hi
    omega
  · refine Finset.sum_eq_zero fun i hi => ?_
    rw [component_apply, if_neg, map_zero, smul_zero]
    have := Finset.card_erase_add_one hi
    omega

/-- The cocycles of one degree. -/
def cocycles (l : ℤ) : Submodule R (Finset (Fin n) → M) :=
  LinearMap.ker (deriv f) ⊓ LinearMap.eqLocus (component l) .id

variable {f} in
theorem mem_cocycles {l : ℤ} {a : Finset (Fin n) → M} : a ∈ cocycles f l ↔
    deriv f a = 0 ∧ ∀ t : Finset (Fin n), (t.card : ℤ) ≠ l → a t = 0 :=
  and_congr Iff.rfl component_eq_self

theorem component_mem_cocycles {a : Finset (Fin n) → M} (ha : deriv f a = 0) (l : ℤ) :
    component (R := R) l a ∈ cocycles f l :=
  mem_cocycles.2 ⟨by rw [deriv_component, ha, map_zero], fun t ht => by
    rw [component_apply, if_neg ht]⟩

/-- The cohomology of the cochains in one degree. -/
abbrev Cohomology (l : ℤ) : Type _ :=
  cocycles f l ⧸ (LinearMap.range (deriv f)).submoduleOf (cocycles f l)

/-- A map of cochains that preserves degrees and is bijective on the cohomology in all degrees
together is bijective on the cohomology in each degree. -/
def cohomologyEquiv {n' : ℕ} {M' : Type*} [AddCommGroup M'] [Module R M']
    {f : Fin n → Module.End R M} {f' : Fin n' → Module.End R M'}
    (φ : (Finset (Fin n) → M) →ₗ[R] (Finset (Fin n') → M'))
    (hφ : ∀ a, φ (deriv f a) = deriv f' (φ a))
    (hdeg : ∀ l a, φ (component (R := R) l a) = component (R := R) l (φ a))
    (hinj : ∀ a, deriv f a = 0 → φ a ∈ LinearMap.range (deriv f') →
      a ∈ LinearMap.range (deriv f))
    (hsurj : ∀ b, deriv f' b = 0 → ∃ a, deriv f a = 0 ∧ φ a - b ∈ LinearMap.range (deriv f'))
    (l : ℤ) : Cohomology f l ≃ₗ[R] Cohomology f' l := by
  have h1 (a : Finset (Fin n) → M) (ha : a ∈ cocycles f l) : φ a ∈ cocycles f' l :=
    ⟨(hφ a).symm.trans ((congrArg φ ha.1).trans (map_zero φ)),
      (hdeg l a).symm.trans (congrArg φ ha.2)⟩
  let ψ := φ.restrict h1
  have h2 : (LinearMap.range (deriv f)).submoduleOf (cocycles f l) ≤
      ((LinearMap.range (deriv f')).submoduleOf (cocycles f' l)).comap ψ := by
    rintro a ⟨c, hc⟩
    exact ⟨φ c, (hφ c).symm.trans (congrArg φ hc)⟩
  refine LinearEquiv.ofBijective (Submodule.mapQ _ _ ψ h2) ⟨?_, fun y => ?_⟩
  · refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective _ x
    have h3 : ψ a ∈ (LinearMap.range (deriv f')).submoduleOf (cocycles f' l) :=
      (Submodule.Quotient.mk_eq_zero _).1 hx
    exact (Submodule.Quotient.mk_eq_zero _).2 (hinj a a.2.1 h3)
  · obtain ⟨b, rfl⟩ := Submodule.mkQ_surjective _ y
    obtain ⟨a, ha, c, hc⟩ := hsurj b b.2.1
    refine ⟨Submodule.mkQ _ ⟨_, component_mem_cocycles f ha l⟩, (Submodule.Quotient.eq _).2
      ⟨component (R := R) (l - 1) c, ?_⟩⟩
    rw [deriv_component, sub_add_cancel, hc, map_sub, ← hdeg]
    exact congrArg (φ (component (R := R) l a) - ·) b.2.2

section Map

variable {M' : Type*} [AddCommGroup M'] [Module R M'] {f : Fin n → Module.End R M}
  {f' : Fin n → Module.End R M'}

/-- Maps that intertwine endomorphisms commute with the differentials. -/
theorem compLeft_deriv {φ : M →ₗ[R] M'} (h : ∀ i x, φ (f i x) = f' i (φ x))
    (a : Finset (Fin n) → M) :
    φ.compLeft _ (deriv f a) = deriv f' (φ.compLeft _ a) := by
  funext t
  rw [deriv_apply, LinearMap.compLeft_apply, Function.comp_apply, deriv_apply, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_zsmul, h]; rfl

theorem compLeft_component (φ : M →ₗ[R] M') (l : ℤ) (a : Finset (Fin n) → M) :
    φ.compLeft _ (component (R := R) l a) = component (R := R) l (φ.compLeft _ a) := by
  funext t
  rw [LinearMap.compLeft_apply, Function.comp_apply, component_apply, component_apply,
    apply_ite φ, map_zero]
  rfl

/-- Isomorphic modules have the same cohomology. -/
def cohomologyCongr (φ : M ≃ₗ[R] M') (h : ∀ i x, φ (f i x) = f' i (φ x)) (l : ℤ) :
    Cohomology f l ≃ₗ[R] Cohomology f' l := by
  have h1 (b : Finset (Fin n) → M') :
      φ.toLinearMap.compLeft _ (φ.symm.toLinearMap.compLeft _ b) = b :=
    funext fun t => φ.apply_symm_apply (b t)
  have h2 (a : Finset (Fin n) → M) :
      φ.symm.toLinearMap.compLeft _ (φ.toLinearMap.compLeft _ a) = a :=
    funext fun t => φ.symm_apply_apply (a t)
  have h3 := compLeft_deriv (f := f') (f' := f) (φ := φ.symm.toLinearMap) fun i x =>
    φ.injective (by simp [h])
  refine cohomologyEquiv (φ.toLinearMap.compLeft _) (compLeft_deriv h)
    (compLeft_component φ.toLinearMap) (fun a _ ⟨c, hc⟩ => ⟨φ.symm.toLinearMap.compLeft _ c, ?_⟩)
    (fun b hb => ⟨φ.symm.toLinearMap.compLeft _ b, ?_, ?_⟩) l
  · rw [← h3, hc, h2]
  · rw [← h3, hb, map_zero]
  · rw [h1, sub_self]
    exact zero_mem _

end Map

section RestrictScalars

variable {A S N : Type*} [CommRing A] [CommRing S] [Algebra A S] [AddCommGroup N]
  [Module A N] [Module S N] [IsScalarTower A S N]

/-- The cohomology over a smaller ring. -/
def cohomologyRestrictScalars (f : Fin n → Module.End S N) (l : ℤ) :
    Cohomology (fun i => (f i).restrictScalars A) l ≃ₗ[A] Cohomology f l := by
  have hd (a : Finset (Fin n) → N) : deriv (fun i => (f i).restrictScalars A) a = deriv f a := by
    funext t
    rw [deriv_apply, deriv_apply]
    rfl
  have hc (a : Finset (Fin n) → N) :
      a ∈ cocycles (fun i => (f i).restrictScalars A) l ↔ a ∈ cocycles f l := by
    rw [mem_cocycles, mem_cocycles, hd]
  let φ : cocycles (fun i => (f i).restrictScalars A) l →ₗ[A] Cohomology f l :=
    { toFun := fun a => Submodule.Quotient.mk ⟨a.1, (hc _).1 a.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine Submodule.quotEquivOfEq _ _ ?_ ≪≫ₗ φ.quotKerEquivOfSurjective fun y => ?_
  · ext a
    have h : φ a = 0 ↔ (a : Finset (Fin n) → N) ∈ LinearMap.range (deriv f) :=
      Submodule.Quotient.mk_eq_zero _
    rw [LinearMap.mem_ker, h]
    exact exists_congr fun c => by rw [hd]; rfl
  · obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective _ y
    exact ⟨⟨a.1, (hc _).2 a.2⟩, rfl⟩

end RestrictScalars

section Complex

variable {A : Type u} [CommRing A] {N : ModuleCat.{v} A} (f : Fin n → (N ⟶ N))
  (h : ∀ i j, f i ≫ f j = f j ≫ f i)

/-- The elements of the Koszul complex as cochains. -/
def coordinates (m : ℤ) : (CochainComplex.koszulComplex n f h).X m →ₗ[A] (Finset (Fin n) → N) :=
  LinearMap.pi fun t => (CochainComplex.koszulProj n f h m t).hom

theorem coordinates_d {m m' : ℤ} (hm : m + 1 = m')
    (x : (CochainComplex.koszulComplex n f h).X m) :
    coordinates f h m' ((CochainComplex.koszulComplex n f h).d m m' x) =
      deriv (fun i => (f i).hom) (coordinates f h m x) := by
  subst hm
  exact koszulProj_d f h m x

theorem coordinates_eq_zero (m : ℤ) (x : (CochainComplex.koszulComplex n f h).X m)
    {t : Finset (Fin n)} (ht : (t.card : ℤ) ≠ m + n) : coordinates f h m x t = 0 :=
  congr($(CochainComplex.koszulProj_eq_zero n f h m t ht).hom x)

theorem coordinates_injective (m : ℤ) : Function.Injective (coordinates f h m) := by
  intro x y hxy
  have e (z : (CochainComplex.koszulComplex n f h).X m) :
      z = ∑ s, CochainComplex.koszulIncl n f h m s (coordinates f h m z s) := by
    have := congr($(CochainComplex.sum_koszulProj_incl n f h m).hom z)
    simp only [ModuleCat.hom_comp, ModuleCat.hom_sum, LinearMap.comp_apply,
      LinearMap.sum_apply] at this
    exact this.symm
  rw [e x, e y, hxy]

theorem exists_coordinates_eq {m : ℤ} {a : Finset (Fin n) → N}
    (ha : ∀ t : Finset (Fin n), (t.card : ℤ) ≠ m + n → a t = 0) :
    ∃ x, coordinates f h m x = a := by
  let s₀ := Finset.univ.filter fun s : Finset (Fin n) => (s.card : ℤ) = m + n
  refine ⟨∑ s ∈ s₀, CochainComplex.koszulIncl n f h m s (a s), funext fun t => ?_⟩
  have h1 (s : Finset (Fin n)) (hs : s ∈ s₀) :
      coordinates f h m (CochainComplex.koszulIncl n f h m s (a s)) t =
        if s = t then a s else 0 := by
    have := congr($(CochainComplex.koszulIncl_proj n f h m s t (Finset.mem_filter.1 hs).2).hom
      (a s))
    rw [ModuleCat.hom_comp, LinearMap.comp_apply] at this
    refine this.trans ?_
    split_ifs <;> rfl
  rw [map_sum, Finset.sum_apply, Finset.sum_congr rfl h1, Finset.sum_ite_eq']
  split_ifs with hs
  · rfl
  · exact (ha t fun h' => hs (Finset.mem_filter.2 ⟨Finset.mem_univ t, h'⟩)).symm

/-- **The homology of the Koszul complex** is the cohomology of the cochains. -/
def homologyEquiv {m l : ℤ} (hl : m + n = l) :
    (CochainComplex.koszulComplex n f h).homology m ≃ₗ[A] Cohomology (fun i => (f i).hom) l := by
  let K := CochainComplex.koszulComplex n f h
  let S := K.sc' (m - 1) m (m + 1)
  let e := (K.homologyIsoSc' (m - 1) m (m + 1) (by simp) (by simp) ≪≫
    S.moduleCatHomologyIso).toLinearEquiv
  let φ : LinearMap.ker S.g.hom →ₗ[A] cocycles (fun i => (f i).hom) l :=
    LinearMap.codRestrict _ (coordinates f h m ∘ₗ Submodule.subtype _) fun x =>
      mem_cocycles.2 ⟨by
        refine (coordinates_d f h rfl x.1).symm.trans ?_
        exact (congrArg _ x.2).trans (map_zero _), fun t ht =>
          coordinates_eq_zero f h m _ (hl ▸ ht)⟩
  have hφ : Function.Surjective (Submodule.mkQ
      ((LinearMap.range (deriv fun i => (f i).hom)).submoduleOf _) ∘ₗ φ) := by
    refine (Submodule.mkQ_surjective _).comp fun a => ?_
    obtain ⟨h1, h2⟩ := mem_cocycles.1 a.2
    obtain ⟨x, hx⟩ := exists_coordinates_eq f h (m := m) fun t ht => h2 t (hl ▸ ht)
    refine ⟨⟨x, coordinates_injective f h (m + 1) ?_⟩, Subtype.ext hx⟩
    exact (coordinates_d f h rfl x).trans ((congrArg _ hx).trans (h1.trans (map_zero _).symm))
  refine e ≪≫ₗ Submodule.quotEquivOfEq _ _ ?_ ≪≫ₗ LinearMap.quotKerEquivOfSurjective _ hφ
  ext x
  rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero]
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨_, (coordinates_d f h (sub_add_cancel m 1) y).symm⟩
  · rintro ⟨b, hb⟩
    obtain ⟨y, hy⟩ := exists_coordinates_eq f h (m := m - 1)
      (a := component (R := A) (l - 1) b) fun t ht => by
        rw [component_apply, if_neg]
        omega
    refine ⟨y, Subtype.ext (coordinates_injective f h m ?_)⟩
    refine (coordinates_d f h (sub_add_cancel m 1) y).trans ?_
    rw [hy, deriv_component, sub_add_cancel, hb]
    exact component_eq_self.2 fun t ht => coordinates_eq_zero f h m _ (hl ▸ ht)

end Complex

end Koszul

end
