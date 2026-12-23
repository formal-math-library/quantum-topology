import Canon.Other.Proofs.Lemmas.Category.LocalDecomposition
import Canon.Other.Proofs.Lemmas.Category.Split.Sum
import Canon.Other.Proofs.Lemmas.Category.SummandOfSum

/-!
# Objects that are local modulo a class

Call `Y` local modulo a class `s` of objects when each idempotent endomorphism of `Y` is, or has
as complement, a sum of maps through objects of `s`. An indecomposable retract of such an object
is then a summand of a sum of objects of `s` or accounts for all of `Y` but such a summand. Hence,
if a category is generated in layers by objects that are local modulo the lower layers, their
classes generate the split Grothendieck group.

## Main statements

* `Canon.isLocalModulo_of_functor`: the image of an object with units and nilpotents as its only
  endomorphisms is local modulo a class, if the functor is full modulo the class.
* `Canon.SplitK0.eq_top_of_layers`: the classes of the layers generate.
-/

noncomputable section

namespace Canon

open CategoryTheory CategoryTheory.Limits

variable {C : Type*} [Category C] [Preadditive C]

/-- The sums of maps from `M` to `N` through objects of the class `s`. -/
def factorsThrough (s : C → Prop) (M N : C) : AddSubgroup (M ⟶ N) :=
  AddSubgroup.closure {f | ∃ (Y : C) (u : M ⟶ Y) (v : Y ⟶ N), s Y ∧ u ≫ v = f}

variable {s t : C → Prop} {M M' N N' : C}

/-- Composing with a sum of maps through the class gives one. -/
lemma comp_mem_factorsThrough (a : M' ⟶ M) (b : N ⟶ N') {f : M ⟶ N}
    (hf : f ∈ factorsThrough s M N) : a ≫ f ≫ b ∈ factorsThrough s M' N' := by
  induction hf using AddSubgroup.closure_induction with
  | mem f hf =>
    obtain ⟨Y, u, v, hY, rfl⟩ := hf
    exact AddSubgroup.subset_closure ⟨Y, a ≫ u, v ≫ b, hY, by simp⟩
  | zero => simp
  | add f g _ _ hf hg => simpa using add_mem hf hg
  | neg f _ hf => simpa using neg_mem hf

/-- A class each object of which is a summand of a sum of objects of another gives no more maps. -/
lemma factorsThrough_le (h : ∀ Y, s Y → IsSummandOfSum t Y) :
    factorsThrough s M N ≤ factorsThrough t M N := by
  refine (AddSubgroup.closure_le _).2 ?_
  rintro _ ⟨Y, u, v, hY, rfl⟩
  obtain ⟨ι, _, Z, a, b, hZ, hab⟩ := h Y hY
  rw [← Category.comp_id u, ← hab, Preadditive.comp_sum, Preadditive.sum_comp]
  exact sum_mem fun i _ =>
    AddSubgroup.subset_closure ⟨Z i, u ≫ a i, b i ≫ v, hZ i, by simp⟩

/-- An object whose identity is a sum of maps through the class is a summand of a sum of its
objects. -/
lemma isSummandOfSum_of_mem (h : 𝟙 M ∈ factorsThrough s M M) : IsSummandOfSum s M := by
  suffices key : ∀ f ∈ factorsThrough s M M, ∃ (n : ℕ) (Y : Fin n → C) (u : ∀ i, M ⟶ Y i)
      (v : ∀ i, Y i ⟶ M), (∀ i, s (Y i)) ∧ ∑ i, u i ≫ v i = f by
    obtain ⟨n, Y, u, v, hY, e⟩ := key _ h
    exact ⟨Fin n, inferInstance, Y, u, v, hY, e⟩
  intro f hf
  induction hf using AddSubgroup.closure_induction with
  | mem f hf =>
    obtain ⟨Y, u, v, hY, rfl⟩ := hf
    exact ⟨1, fun _ => Y, fun _ => u, fun _ => v, fun _ => hY, by simp⟩
  | zero => exact ⟨0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, by simp⟩
  | add f g _ _ hf hg =>
    obtain ⟨n, Y, u, v, hY, rfl⟩ := hf
    obtain ⟨n', Y', u', v', hY', rfl⟩ := hg
    refine ⟨n + n', Fin.append Y Y',
      Fin.addCases (fun i => u i ≫ eqToHom (Fin.append_left Y Y' i).symm)
        fun i => u' i ≫ eqToHom (Fin.append_right Y Y' i).symm,
      Fin.addCases (fun i => eqToHom (Fin.append_left Y Y' i) ≫ v i)
        fun i => eqToHom (Fin.append_right Y Y' i) ≫ v' i, ?_, ?_⟩
    · intro i
      induction i using Fin.addCases with
      | left i => rw [Fin.append_left]; exact hY i
      | right i => rw [Fin.append_right]; exact hY' i
    · simp [Fin.sum_univ_add]
  | neg f _ hf =>
    obtain ⟨n, Y, u, v, hY, rfl⟩ := hf
    exact ⟨n, Y, fun i => -u i, v, hY, by simp⟩

/-- Each idempotent endomorphism of `Y`, or its complement, is a sum of maps through objects of
the class `s`. -/
def IsLocalModulo (s : C → Prop) (Y : C) : Prop :=
  ∀ e : Y ⟶ Y, e ≫ e = e → e ∈ factorsThrough s Y Y ∨ 𝟙 Y - e ∈ factorsThrough s Y Y

/-- The image of an object all of whose endomorphisms are units or nilpotent is local modulo a
class if every endomorphism of the image is an image modulo that class. -/
lemma isLocalModulo_of_functor {D : Type*} [Category D] (F : D ⥤ C) {Z : D} [Preadditive D]
    [F.Additive] (hZ : ∀ g : End Z, IsUnit g ∨ IsNilpotent g)
    (h : ∀ f : F.obj Z ⟶ F.obj Z, ∃ g : Z ⟶ Z, f - F.map g ∈ factorsThrough s _ _) :
    IsLocalModulo s (F.obj Z) := by
  intro e he
  obtain ⟨g, hg⟩ := h e
  set low := factorsThrough s (F.obj Z) (F.obj Z)
  rcases hZ (End.of g) with hu | ⟨n, hn⟩
  · refine .inr ?_
    have hi : IsIso g := (isUnit_iff_isIso _).1 hu
    have h1 : (e - F.map g) ≫ (𝟙 _ - e) ∈ low := by
      simpa using comp_mem_factorsThrough (𝟙 _) (𝟙 (F.obj Z) - e) hg
    rw [Preadditive.sub_comp, Preadditive.comp_sub, Category.comp_id, he, sub_self, zero_sub]
      at h1
    simpa using comp_mem_factorsThrough (F.map (inv g)) (𝟙 _) (neg_mem h1)
  · refine .inl ?_
    have key : ∀ m : ℕ, e - F.map ((End.of g) ^ (m + 1) : End Z) ∈ low := fun m => by
      induction m with
      | zero => simpa [pow_one] using hg
      | succ m ih =>
        have h1 : e ≫ (e - F.map g) ∈ low := by
          simpa using comp_mem_factorsThrough e (𝟙 _) hg
        have h2 : (e - F.map ((End.of g) ^ (m + 1) : End Z)) ≫ F.map g ∈ low := by
          simpa using comp_mem_factorsThrough (𝟙 _) (F.map g) ih
        rw [pow_succ' (End.of g) (m + 1)]
        show e - F.map (((End.of g) ^ (m + 1) : End Z) ≫ g) ∈ low
        rw [Preadditive.comp_sub, he] at h1
        rw [Preadditive.sub_comp, ← F.map_comp] at h2
        have := add_mem h1 h2
        rwa [sub_add_sub_cancel] at this
    have := key n
    rw [pow_succ, hn, zero_mul] at this
    simpa using this

namespace SplitK0

variable (k : Type*) [Field k] [Linear k C] [IsIdempotentComplete C]
  [∀ X : C, FiniteDimensional k (X ⟶ X)]

include k in
/-- If every object is a summand of a sum of objects in some layers, and each object of a layer
has its class in `S` and is local modulo the lower layers, then `S` is the whole group. -/
theorem eq_top_of_layers (S : AddSubgroup (SplitK0 C)) (G : ℕ → C → Prop)
    (htop : ∀ X, ∃ n, IsSummandOfSum (fun Y => ∃ m < n, G m Y) X)
    (hG : ∀ n Y, G n Y →
      SplitK0.of Y ∈ S ∧ IsLocalModulo (fun Z => ∃ m < n, G m Z) Y) :
    S = ⊤ := by
  suffices key : ∀ n X, IsSummandOfSum (fun Y => ∃ m < n, G m Y) X → SplitK0.of X ∈ S by
    have h : QuotientAddGroup.mk' S = 0 :=
      SplitK0.hom_ext fun X => (QuotientAddGroup.eq_zero_iff _).2
        ((htop X).elim fun n hn => key n X hn)
    exact eq_top_iff.2 fun x _ => (QuotientAddGroup.eq_zero_iff x).1 (DFunLike.congr_fun h x)
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro X hX
  obtain ⟨N, P, s', r', hsr, -, -, hloc, hclass⟩ := exists_local_decomposition k X
  rw [hclass]
  refine sum_mem fun t _ => ?_
  have : IsLocalRing (End (P t)) := hloc t
  obtain ⟨ι, _, Y, u, v, hY, hsum⟩ := hX
  obtain ⟨a, -, ha⟩ := exists_isUnit_of_sum_eq_id Finset.univ (fun a => s' t ≫ u a)
    (fun a => v a ≫ r' t) (by
      simp only [Category.assoc, ← Preadditive.comp_sum]
      simp only [← Category.assoc (u _), ← Preadditive.sum_comp, hsum, Category.id_comp, hsr t])
  obtain ⟨m, hm, hGm⟩ := hY a
  obtain ⟨hS, hlocal⟩ := hG m _ hGm
  obtain ⟨i, r, hir⟩ : ∃ (i : P t ⟶ Y a) (r : Y a ⟶ P t), i ≫ r = 𝟙 (P t) :=
    ⟨s' t ≫ u a, (v a ≫ r' t) ≫ inv ((s' t ≫ u a) ≫ v a ≫ r' t), by
      rw [← Category.assoc, IsIso.hom_inv_id]⟩
  have he : (r ≫ i) ≫ r ≫ i = r ≫ i := by rw [Category.assoc, reassoc_of% hir]
  rcases hlocal (r ≫ i) he with h | h
  · refine ih m hm _ (isSummandOfSum_of_mem ?_)
    have h' := comp_mem_factorsThrough i r h
    rwa [show i ≫ (r ≫ i) ≫ r = 𝟙 (P t) by rw [Category.assoc, reassoc_of% hir, hir]] at h'
  · obtain ⟨Q, j, p, hjp, hpj⟩ := IsIdempotentComplete.idempotents_split (Y a) (𝟙 _ - r ≫ i)
      (by simp [Preadditive.sub_comp, Preadditive.comp_sub, he])
    have hQ : SplitK0.of Q ∈ S := by
      refine ih m hm _ (isSummandOfSum_of_mem ?_)
      have h' := comp_mem_factorsThrough j p h
      rwa [← hpj, Category.assoc, reassoc_of% hjp, hjp] at h'
    have hjr : j ≫ r = 0 := by
      have : j ≫ (p ≫ j) ≫ r = 0 := by
        rw [hpj, Preadditive.sub_comp, Category.id_comp, Category.assoc, hir, Category.comp_id,
          sub_self, comp_zero]
      rwa [Category.assoc, reassoc_of% hjp] at this
    have hip : i ≫ p = 0 := by
      have : i ≫ (p ≫ j) ≫ p = 0 := by
        rw [hpj, Preadditive.sub_comp, Preadditive.comp_sub, Category.id_comp, Category.assoc,
          reassoc_of% hir, sub_self]
      rwa [Category.assoc, hjp, Category.comp_id] at this
    have hsplit := of_eq_sum (Y := fun b : Bool => if b then P t else Q) Finset.univ
      (fun b => match b with | true => r | false => p)
      (fun b => match b with | true => i | false => j)
      (by simp [hpj]) (by intro b _; cases b <;> simp [hir, hjp])
      (by intro b _ b' _ hbb; cases b <;> cases b' <;> simp_all)
    simp only [Fintype.sum_bool, if_true, Bool.false_eq_true, if_false] at hsplit
    rw [show SplitK0.of (P t) = SplitK0.of (Y a) - SplitK0.of Q by rw [hsplit]; simp]
    exact sub_mem hS hQ

end SplitK0

end Canon

end
