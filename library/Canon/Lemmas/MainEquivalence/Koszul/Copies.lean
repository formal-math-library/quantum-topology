import Canon.Lemmas.ClassicalLanglands.Koszul.Coordinates
import Canon.Lemmas.MainEquivalence.Koszul.ConeLength
import Canon.Lemmas.MainEquivalence.Koszul.Permutation
import Canon.Lemmas.MainEquivalence.Koszul.WeylPair
import Mathlib.Algebra.Ring.Subring.Basic

/-!
# Koszul complexes of powers of derivatives

Let `f₁, …, f_n` be commuting endomorphisms of a vector space in characteristic zero. If `f_i` has a
partner `v` with `[f_i, v] = 1` that commutes with the other `f_j`, then replacing `f_i` by its
`k`-th power multiplies the length of the Koszul homology by `k`.

## Main results

* `CochainComplex.endKoszul`: the Koszul complex of commuting endomorphisms of a module.
* `CochainComplex.endKoszulHomology`: the action of commuting endomorphisms on its homology.
* `CochainComplex.length_homology_endKoszul_succ`: kernel and cokernel of one endomorphism.
* `CochainComplex.length_homology_endKoszul_pow`: powers of derivatives.
-/

noncomputable section

open CategoryTheory Limits HomologicalComplex

universe v u

namespace CochainComplex

section Additive

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasBinaryBiproducts C] [HasZeroObject C]
  {N N' : C} {n : ℕ} {f : Fin n → (N ⟶ N)} {f' : Fin n → (N' ⟶ N')}
  (h : ∀ i j, f i ≫ f j = f j ≫ f i) (h' : ∀ i j, f' i ≫ f' j = f' j ≫ f' i)

/-- A map of Koszul complexes in coordinates. -/
theorem koszulMap_f_eq_sum (a : N ⟶ N') (ha : ∀ i, f i ≫ a = a ≫ f' i) (m : ℤ) :
    (koszulMap h h' a ha).f m = ∑ s, koszulProj n f h m s ≫ a ≫ koszulIncl n f' h' m s := by
  rw [← Category.comp_id ((koszulMap h h' a ha).f m), ← sum_koszulProj_incl n f' h' m,
    Preadditive.comp_sum]
  exact Finset.sum_congr rfl fun s _ => by
    rw [← Category.assoc, koszulMap_proj n f f' h h' a ha, Category.assoc]

/-- Maps of Koszul complexes are additive. -/
theorem koszulMap_add (a b : N ⟶ N') (ha : ∀ i, f i ≫ a = a ≫ f' i)
    (hb : ∀ i, f i ≫ b = b ≫ f' i) (hab : ∀ i, f i ≫ (a + b) = (a + b) ≫ f' i) :
    koszulMap h h' (a + b) hab = koszulMap h h' a ha + koszulMap h h' b hb := by
  ext m
  simp only [add_f_apply, koszulMap_f_eq_sum, Preadditive.add_comp, Preadditive.comp_add,
    Finset.sum_add_distrib]

/-- The identity induces the identity of the Koszul complex. -/
theorem koszulMap_id (ha : ∀ i, f i ≫ 𝟙 N = 𝟙 N ≫ f i) : koszulMap h h (𝟙 N) ha = 𝟙 _ := by
  ext m
  simp only [koszulMap_f_eq_sum, Category.id_comp, sum_koszulProj_incl, id_f]

/-- Maps of Koszul complexes respect composition. -/
theorem koszulMap_comp {N'' : C} {f'' : Fin n → (N'' ⟶ N'')}
    (h'' : ∀ i j, f'' i ≫ f'' j = f'' j ≫ f'' i) (a : N ⟶ N') (b : N' ⟶ N'')
    (ha : ∀ i, f i ≫ a = a ≫ f' i) (hb : ∀ i, f' i ≫ b = b ≫ f'' i)
    (hab : ∀ i, f i ≫ a ≫ b = (a ≫ b) ≫ f'' i) :
    koszulMap h h'' (a ≫ b) hab = koszulMap h h' a ha ≫ koszulMap h' h'' b hb := by
  ext m
  rw [comp_f, koszulMap_f_eq_sum h h'', koszulMap_f_eq_sum h' h'', Preadditive.comp_sum]
  exact Finset.sum_congr rfl fun s _ => by
    rw [← Category.assoc ((koszulMap h h' a ha).f m), koszulMap_proj n f f' h h' a ha]
    simp only [Category.assoc]

end Additive

variable {R : Type u} [Ring R] {M : Type v} [AddCommGroup M] [Module R M] {n : ℕ}

/-- Commuting endomorphisms of a module commute as maps. -/
theorem ofHom_comm {f g : Module.End R M} (h : Commute f g) :
    ModuleCat.ofHom f ≫ ModuleCat.ofHom g = ModuleCat.ofHom g ≫ ModuleCat.ofHom f :=
  ModuleCat.hom_ext h.symm.eq

/-- The Koszul complex of commuting endomorphisms of a module. -/
abbrev endKoszul (f : Fin n → Module.End R M) (h : ∀ i j, Commute (f i) (f j)) :
    CochainComplex (ModuleCat.{v} R) ℤ :=
  koszulComplex n (fun i => ModuleCat.ofHom (f i)) fun i j => ofHom_comm (h i j)

variable (f : Fin n → Module.End R M) (h : ∀ i j, Commute (f i) (f j))

variable {f} in
/-- The elements of the centralizer are equivariant. -/
theorem centralizer_comm (a : Subring.centralizer (Set.range f)) (i : Fin n) :
    ModuleCat.ofHom (f i) ≫ ModuleCat.ofHom a.1 = ModuleCat.ofHom a.1 ≫ ModuleCat.ofHom (f i) :=
  ofHom_comm (a.2 (f i) ⟨i, rfl⟩)

/-- The endomorphisms that commute with the given ones act on the Koszul complex. -/
def endKoszulMap (a : Subring.centralizer (Set.range f)) : endKoszul f h ⟶ endKoszul f h :=
  koszulMap (fun i j => ofHom_comm (h i j)) (fun i j => ofHom_comm (h i j)) (ModuleCat.ofHom a.1)
    (centralizer_comm a)

/-- The identity acts as the identity. -/
theorem endKoszulMap_one : endKoszulMap f h 1 = 𝟙 _ :=
  koszulMap_id (fun i j => ofHom_comm (h i j)) fun _ => rfl

/-- The action on the Koszul complex respects products. -/
theorem endKoszulMap_mul (a b : Subring.centralizer (Set.range f)) :
    endKoszulMap f h (a * b) = endKoszulMap f h b ≫ endKoszulMap f h a :=
  koszulMap_comp (fun i j => ofHom_comm (h i j)) (fun i j => ofHom_comm (h i j))
    (fun i j => ofHom_comm (h i j)) (ModuleCat.ofHom b.1) (ModuleCat.ofHom a.1)
    (centralizer_comm b) (centralizer_comm a) (centralizer_comm (a * b))

/-- The action on the Koszul complex respects sums. -/
theorem endKoszulMap_add (a b : Subring.centralizer (Set.range f)) :
    endKoszulMap f h (a + b) = endKoszulMap f h a + endKoszulMap f h b :=
  koszulMap_add (fun i j => ofHom_comm (h i j)) (fun i j => ofHom_comm (h i j))
    (ModuleCat.ofHom a.1) (ModuleCat.ofHom b.1) (centralizer_comm a) (centralizer_comm b)
    (centralizer_comm (a + b))

/-- The endomorphisms that commute with the given ones act on the homology of the Koszul
complex. -/
def endKoszulHomology (m : ℤ) :
    Subring.centralizer (Set.range f) →+* Module.End R ((endKoszul f h).homology m) :=
  RingHom.mk' ⟨⟨fun a => (homologyMap (endKoszulMap f h a) m).hom, by
      rw [endKoszulMap_one, homologyMap_id]
      rfl⟩, fun a b => by
    change (homologyMap (endKoszulMap f h (a * b)) m).hom = _
    rw [endKoszulMap_mul, homologyMap_comp]
    rfl⟩ fun a b => by
    change (homologyMap (endKoszulMap f h (a + b)) m).hom = _
    rw [endKoszulMap_add, homologyMap_add]
    rfl

/-- A Koszul complex is a cone of any of its endomorphisms. -/
theorem nonempty_endKoszul_succ_iso (g : Fin (n + 1) → Module.End R M)
    (hg : ∀ i j, Commute (g i) (g j)) (i : Fin (n + 1)) :
    Nonempty (endKoszul g hg ≅ mappingCone (endKoszulMap (fun j => g (i.succAbove j))
      (fun _ _ => hg _ _) ⟨g i, by rintro _ ⟨j, rfl⟩; exact hg _ _⟩)) := by
  let e : Equiv.Perm (Fin (n + 1)) := (finSuccEquiv' (Fin.last n)).trans (finSuccEquiv' i).symm
  obtain ⟨e₁⟩ := nonempty_iteratedCone_comp_perm (endInDegreeZero fun j => ModuleCat.ofHom (g j))
    (fun j k => by simp only [endInDegreeZero, ← Functor.map_comp, ofHom_comm (hg j k)]) e
  have e₂ := koszulSnocIso (fun j => ModuleCat.ofHom (g (e j))) fun _ _ => ofHom_comm (hg _ _)
  have key : ∀ (f : Fin n → Module.End R M) (a : Module.End R M) (hf : ∀ i j, Commute (f i) (f j))
      (ha : a ∈ Subring.centralizer (Set.range f)), f = (fun j => g (e j.castSucc)) →
      a = g (e (Fin.last n)) → Nonempty (mappingCone (lastKoszulMap
        (fun j => ModuleCat.ofHom (g (e j))) fun _ _ => ofHom_comm (hg _ _)) ≅
          mappingCone (endKoszulMap f hf ⟨a, ha⟩)) := by
    rintro _ _ _ _ rfl rfl
    exact ⟨Iso.refl _⟩
  have he (j : Fin n) : finSuccEquiv' (Fin.last n) j.castSucc = some j := by
    rw [← Fin.succAbove_last_apply j, finSuccEquiv'_succAbove]
  obtain ⟨e₃⟩ := key (fun j => g (i.succAbove j)) (g i) _ _
    (funext fun j => by simp [e, he]) (by simp [e])
  exact ⟨e₁ ≪≫ e₂ ≪≫ e₃⟩

/-- **The homology of a Koszul complex** is as long as a cokernel and a kernel of any of the
endomorphisms on the homology of the Koszul complex of the others. -/
theorem length_homology_endKoszul_succ (g : Fin (n + 1) → Module.End R M)
    (hg : ∀ i j, Commute (g i) (g j)) (i : Fin (n + 1)) (f : Fin n → Module.End R M)
    (hf : ∀ i j, Commute (f i) (f j)) (hfg : ∀ j, f j = g (i.succAbove j))
    (a : Subring.centralizer (Set.range f)) (ha : a.1 = g i) (m : ℤ) :
    Module.length R ((endKoszul g hg).homology m) =
      Module.length R (_ ⧸ LinearMap.range (endKoszulHomology f hf m a)) +
        Module.length R (LinearMap.ker (endKoszulHomology f hf (m + 1) a)) := by
  obtain rfl : f = fun j => g (i.succAbove j) := funext hfg
  obtain ⟨e⟩ := nonempty_endKoszul_succ_iso g hg i
  obtain ⟨a, ha'⟩ := a
  obtain rfl : a = g i := ha
  exact (((homologyFunctor _ _ m).mapIso e).toLinearEquiv.length_eq).trans
    (length_homology_mappingCone _ m)

section Powers

variable {K : Type u} [Field K] [CharZero K] {M : Type v} [AddCommGroup M] [Module K M] {n : ℕ}

/-- **Replacing a derivative by a power** multiplies the length of the Koszul homology. -/
theorem length_homology_endKoszul_update (f : Fin n → Module.End K M)
    (hf : ∀ i j, Commute (f i) (f j)) (i : Fin n) (v : Module.End K M)
    (hv : f i * v = v * f i + 1) (hfv : ∀ j, j ≠ i → Commute (f j) v) (k : ℕ)
    (hf' : ∀ j l, Commute (Function.update f i (f i ^ k) j) (Function.update f i (f i ^ k) l))
    (m : ℤ) :
    Module.length K ((endKoszul (Function.update f i (f i ^ k)) hf').homology m) =
      k * Module.length K ((endKoszul f hf).homology m) := by
  obtain _ | n := n
  · exact i.elim0
  let b : Fin n → Module.End K M := fun j => f (i.succAbove j)
  have hb : ∀ j l, Commute (b j) (b l) := fun _ _ => hf _ _
  let a : Subring.centralizer (Set.range b) := ⟨f i, by rintro _ ⟨j, rfl⟩; exact hf _ _⟩
  let c : Subring.centralizer (Set.range b) :=
    ⟨v, by rintro _ ⟨j, rfl⟩; exact hfv _ (i.succAbove_ne j)⟩
  have hac : a * c = c * a + 1 := Subtype.ext hv
  have h (m : ℤ) := congrArg (endKoszulHomology b hb m) hac
  simp only [map_mul, map_add, map_one] at h
  rw [length_homology_endKoszul_succ f hf i b hb (fun _ => rfl) a rfl,
    length_homology_endKoszul_succ _ hf' i b hb
      (fun j => (Function.update_of_ne (i.succAbove_ne j) _ _).symm) (a ^ k)
      (by simp [a]), map_pow, map_pow, Module.End.length_quotient_range_pow_of_partner (h m),
    Module.End.length_ker_pow_of_partner (h (m + 1)), mul_add]

/-- **Koszul complexes of powers of derivatives.** Let the commuting endomorphisms `f i` have
partners `v` with `[f i, v] = 1` that commute with the other `f j`. Then the homology of the Koszul
complex of the powers `f i ^ e i` is `∏ e i` times as long as that of the `f i`. Partners are needed
for exponents other than one only. -/
theorem length_homology_endKoszul_pow (f : Fin n → Module.End K M)
    (hf : ∀ i j, Commute (f i) (f j)) (e : Fin n → ℕ)
    (hv : ∀ i, e i ≠ 1 → ∃ v : Module.End K M, f i * v = v * f i + 1 ∧
      ∀ j, j ≠ i → Commute (f j) v) (m : ℤ) :
    Module.length K ((endKoszul (fun i => f i ^ e i)
        fun i j => (hf i j).pow_pow _ _).homology m) =
      (∏ i, e i : ℕ) * Module.length K ((endKoszul f hf).homology m) := by
  classical
  suffices key : ∀ (s : Finset (Fin n)) (g : Fin n → Module.End K M)
      (hg : ∀ i j, Commute (g i) (g j)), (∀ i, g i = if i ∈ s then f i ^ e i else f i) →
      Module.length K ((endKoszul g hg).homology m) =
        (∏ i ∈ s, e i : ℕ) * Module.length K ((endKoszul f hf).homology m) from
    key Finset.univ _ _ fun i => by simp
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro g hg h
    obtain rfl : g = f := funext fun i => by simpa using h i
    simp
  | insert i s hi ih =>
    intro g hg h
    let g₀ (j : Fin n) : Module.End K M := if j ∈ s then f j ^ e j else f j
    have hpow (j : Fin n) : ∃ a, g₀ j = f j ^ a := by
      by_cases hj : j ∈ s
      · exact ⟨e j, if_pos hj⟩
      · exact ⟨1, (if_neg hj).trans (pow_one _).symm⟩
    have hg₀ : ∀ j l, Commute (g₀ j) (g₀ l) := fun j l => by
      obtain ⟨a, ha⟩ := hpow j
      obtain ⟨b, hb⟩ := hpow l
      rw [ha, hb]
      exact (hf j l).pow_pow a b
    have hi₀ : g₀ i = f i := if_neg hi
    rw [Finset.prod_insert hi, Nat.cast_mul, mul_assoc, ← ih g₀ hg₀ fun _ => rfl]
    by_cases he : e i = 1
    · obtain rfl : g = g₀ := funext fun j => by
        rcases eq_or_ne j i with rfl | hj
        · simp [h, hi₀, he]
        · simp [h, hj, g₀]
      simp [he]
    · obtain rfl : g = Function.update g₀ i (g₀ i ^ e i) := funext fun j => by
        rcases eq_or_ne j i with rfl | hj
        · simp [h, hi₀]
        · simp [h, hj, g₀]
      obtain ⟨v, hv, hfv⟩ := hv i he
      refine length_homology_endKoszul_update g₀ hg₀ i v (by rwa [hi₀]) (fun j hj => ?_) (e i) hg m
      obtain ⟨a, ha⟩ := hpow j
      exact ha ▸ (hfv j hj).pow_left a

end Powers

end CochainComplex

end
