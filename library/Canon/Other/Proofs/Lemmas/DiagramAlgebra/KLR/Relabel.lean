import Canon.Other.Proofs.DiagramAlgebra.KLR.Basic

/-!
# Colours along an injective map

An injective map of colours pulls a Cartan datum and its parameters back, and the KLR algebra of a
weight of the smaller set of colours is that of its image.

## Main definitions

* `Canon.CartanDatum.comap`, `Canon.KLRParameters.comap`: the pulled back datum and parameters.
* `Canon.KLR.relabel`: the isomorphism of KLR algebras.
-/

noncomputable section

namespace Canon

universe u v w

variable {I : Type u} {J : Type w} {k : Type v} [CommRing k]

/-- The datum on the colours `j` in which they count as the colours `f j`. -/
def CartanDatum.comap (D : CartanDatum I) (f : J ↪ I) : CartanDatum J where
  a i j := D.a (f i) (f j)
  d i := D.d (f i)
  d_pos i := D.d_pos (f i)
  a_self i := D.a_self (f i)
  a_nonpos _ _ h := D.a_nonpos (f.injective.ne h)
  symmetrizable i j := D.symmetrizable (f i) (f j)

/-- The parameters of the colours `f j`. -/
def KLRParameters.comap {D : CartanDatum I} (P : KLRParameters D k) (f : J ↪ I) :
    KLRParameters (D.comap f) k where
  Q i j := P.Q (f i) (f j)
  Q_self i := P.Q_self (f i)
  Q_swap i j := P.Q_swap (f i) (f j)
  isWeightedHomogeneous _ _ h := P.isWeightedHomogeneous (f.injective.ne h)
  isUnit_coeff _ _ h := P.isUnit_coeff (f.injective.ne h)

namespace KLR

open FreeAlgebra (ι)

lemma swapAt_map {α β : Type*} (g : α → β) :
    ∀ (l : List α) (a : ℕ), swapAt (l.map g) a = (swapAt l a).map g
  | [], a => by cases a <;> rfl
  | [_], a => by rcases a with _ | a <;> simp [swapAt]
  | i :: j :: l, 0 => rfl
  | i :: j :: l, a + 1 => by
    simp only [List.map_cons, swapAt]
    rw [← List.map_cons, swapAt_map g (j :: l) a]

variable {D : CartanDatum I} (P : KLRParameters D k) (f : J ↪ I) {ν : J →₀ ℕ} {ν' : I →₀ ℕ}
  (h : ν.mapDomain f = ν')

include h in
lemma size_eq_of_mapDomain_eq : size ν = size ν' := by
  rw [size, size, ← h, ← Finsupp.toMultiset_map, Multiset.card_map]

/-- The image of a colour sequence. -/
def seqMap (s : Seq ν) : Seq ν' :=
  ⟨s.1.map f, by rw [← Multiset.map_coe, s.2, Finsupp.toMultiset_map, h]⟩

lemma seqMap_bijective : Function.Bijective (seqMap f h) := by
  refine ⟨fun s t e => Seq.ext (List.map_injective_iff.2 f.injective (congrArg Seq.val e)),
    fun s => ?_⟩
  have hmem : ∀ i ∈ s.1, i ∈ Set.range f := fun i hi => by
    have hi' : i ∈ (s.1 : Multiset I) := hi
    rw [s.2, ← h, ← Finsupp.toMultiset_map, Multiset.mem_map] at hi'
    obtain ⟨j, _, rfl⟩ := hi'
    exact ⟨j, rfl⟩
  obtain ⟨l, hl⟩ : s.1 ∈ Set.range (List.map f) := by rwa [Set.range_list_map]
  refine ⟨⟨l, Multiset.map_injective f.injective ?_⟩, Seq.ext hl⟩
  rw [Multiset.map_coe, hl, s.2, Finsupp.toMultiset_map, h]

/-- The colour sequences of a weight and of its image. -/
def seqEquiv : Seq ν ≃ Seq ν' := Equiv.ofBijective _ (seqMap_bijective f h)

lemma seqEquiv_val (s : Seq ν) : (seqEquiv f h s).1 = s.1.map f := rfl

lemma seqEquiv_swap (s : Seq ν) (a : ℕ) : seqEquiv f h (s.swap a) = (seqEquiv f h s).swap a :=
  Seq.ext (swapAt_map _ _ _).symm

/-- The generators of a weight and of its image. -/
def genEquiv : Gen ν ≃ Gen ν' := Equiv.sumCongr (seqEquiv f h) (Equiv.refl _)

lemma algHom_ite {A B : Type*} [Semiring A] [Algebra k A] [Semiring B] [Algebra k B]
    (g : A →ₐ[k] B) (p : Prop) [Decidable p] (a b : A) :
    g (if p then a else b) = if p then g a else g b :=
  apply_ite g p a b

/-- The generators carry relations to relations. -/
lemma rel_genEquiv {b c : FreeAlgebra k (Gen ν)} (hr : Rel (P.comap f) ν b c) :
    Rel P ν' (FreeAlgebra.lift k (ι k ∘ genEquiv f h) b)
      (FreeAlgebra.lift k (ι k ∘ genEquiv f h) c) := by
  have hsize := size_eq_of_mapDomain_eq f h
  cases hr <;>
    simp only [map_mul, map_sub, map_zero, map_one, map_sum, map_evalPair, map_dividedDiff,
      algHom_ite, FreeAlgebra.lift_ι_apply,
      Function.comp_apply, genEquiv, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
      Equiv.refl_apply]
  case e_mul_e s t =>
    rw [← (seqEquiv f h).apply_eq_iff_eq]
    exact .e_mul_e _ _
  case sum_e => rw [Equiv.sum_comp (seqEquiv f h) fun s => ι k (Gen.e s)]; exact .sum_e
  case x_out a ha => exact .x_out a (hsize ▸ ha)
  case tau_out a ha => exact .tau_out a (hsize ▸ ha)
  case x_mul_e a s => exact .x_mul_e a _
  case tau_mul_e a s => rw [seqEquiv_swap]; exact .tau_mul_e a _
  case x_mul_x a b => exact .x_mul_x a b
  case tau_mul_tau a b hab => exact .tau_mul_tau a b hab
  case tau_mul_x a b h1 h2 => exact .tau_mul_x a b h1 h2
  case tau_mul_x_left s l₁ l₂ i j hs =>
    have := Rel.tau_mul_x_left (P := P) (seqEquiv f h s) (l₁.map f) (l₂.map f) (f i) (f j)
      (by simp [seqEquiv_val, hs])
    rcases eq_or_ne i j with rfl | hij
    · simpa using this
    · simpa [hij, f.injective.ne hij] using this
  case x_mul_tau_left s l₁ l₂ i j hs =>
    have := Rel.x_mul_tau_left (P := P) (seqEquiv f h s) (l₁.map f) (l₂.map f) (f i) (f j)
      (by simp [seqEquiv_val, hs])
    rcases eq_or_ne i j with rfl | hij
    · simpa using this
    · simpa [hij, f.injective.ne hij] using this
  case tau_sq s l₁ l₂ i j hs =>
    have := Rel.tau_sq (P := P) (seqEquiv f h s) (l₁.map f) (l₂.map f) (f i) (f j)
      (by simp [seqEquiv_val, hs])
    simpa only [List.length_map, KLRParameters.comap] using this
  case braid s l₁ l₂ i j l hs =>
    have := Rel.braid (P := P) (seqEquiv f h s) (l₁.map f) (l₂.map f) (f i) (f j) (f l)
      (by simp [seqEquiv_val, hs])
    rcases eq_or_ne i l with rfl | hil
    · simpa [KLRParameters.comap] using this
    · simpa [hil, f.injective.ne hil] using this

/-- The generators carry relations back to relations. -/
lemma rel_genEquiv_symm {b c : FreeAlgebra k (Gen ν')} (hr : Rel P ν' b c) :
    Rel (P.comap f) ν (FreeAlgebra.lift k (ι k ∘ (genEquiv f h).symm) b)
      (FreeAlgebra.lift k (ι k ∘ (genEquiv f h).symm) c) := by
  have hsize := size_eq_of_mapDomain_eq f h
  have hval (s : Seq ν') : ((seqEquiv f h).symm s).1.map f = s.1 := by
    rw [← seqEquiv_val f h, Equiv.apply_symm_apply]
  have hswap (s : Seq ν') (a : ℕ) :
      (seqEquiv f h).symm (s.swap a) = ((seqEquiv f h).symm s).swap a :=
    (seqEquiv f h).injective (by rw [seqEquiv_swap]; simp)
  cases hr <;>
    simp only [map_mul, map_sub, map_zero, map_one, map_sum, map_evalPair, map_dividedDiff,
      algHom_ite, FreeAlgebra.lift_ι_apply,
      Function.comp_apply, genEquiv, Equiv.sumCongr_symm, Equiv.sumCongr_apply, Sum.map_inl,
      Sum.map_inr, Equiv.refl_symm, Equiv.refl_apply]
  case e_mul_e s t =>
    rw [← (seqEquiv f h).symm.apply_eq_iff_eq]
    exact .e_mul_e _ _
  case sum_e => rw [Equiv.sum_comp (seqEquiv f h).symm fun s => ι k (Gen.e s)]; exact .sum_e
  case x_out a ha => exact .x_out a (hsize.symm ▸ ha)
  case tau_out a ha => exact .tau_out a (hsize.symm ▸ ha)
  case x_mul_e a s => exact .x_mul_e a _
  case tau_mul_e a s => rw [hswap]; exact .tau_mul_e a _
  case x_mul_x a b => exact .x_mul_x a b
  case tau_mul_tau a b hab => exact .tau_mul_tau a b hab
  case tau_mul_x a b h1 h2 => exact .tau_mul_x a b h1 h2
  case tau_mul_x_left s l₁ l₂ i j hs =>
    obtain ⟨m₁, m, hm, rfl, hm'⟩ := List.map_eq_append_iff.1 ((hval s).trans hs)
    obtain ⟨i, m', rfl, rfl, hm''⟩ := List.map_eq_cons_iff.1 hm'
    obtain ⟨j, m₂, rfl, rfl, rfl⟩ := List.map_eq_cons_iff.1 hm''
    have := Rel.tau_mul_x_left (P := P.comap f) _ m₁ m₂ i j hm
    rcases eq_or_ne i j with rfl | hij
    · simpa using this
    · simpa [hij, f.injective.ne hij] using this
  case x_mul_tau_left s l₁ l₂ i j hs =>
    obtain ⟨m₁, m, hm, rfl, hm'⟩ := List.map_eq_append_iff.1 ((hval s).trans hs)
    obtain ⟨i, m', rfl, rfl, hm''⟩ := List.map_eq_cons_iff.1 hm'
    obtain ⟨j, m₂, rfl, rfl, rfl⟩ := List.map_eq_cons_iff.1 hm''
    have := Rel.x_mul_tau_left (P := P.comap f) _ m₁ m₂ i j hm
    rcases eq_or_ne i j with rfl | hij
    · simpa using this
    · simpa [hij, f.injective.ne hij] using this
  case tau_sq s l₁ l₂ i j hs =>
    obtain ⟨m₁, m, hm, rfl, hm'⟩ := List.map_eq_append_iff.1 ((hval s).trans hs)
    obtain ⟨i, m', rfl, rfl, hm''⟩ := List.map_eq_cons_iff.1 hm'
    obtain ⟨j, m₂, rfl, rfl, rfl⟩ := List.map_eq_cons_iff.1 hm''
    simpa only [List.length_map, KLRParameters.comap] using
      Rel.tau_sq (P := P.comap f) _ m₁ m₂ i j hm
  case braid s l₁ l₂ i j l hs =>
    obtain ⟨m₁, m, hm, rfl, hm'⟩ := List.map_eq_append_iff.1 ((hval s).trans hs)
    obtain ⟨i, m', rfl, rfl, hm''⟩ := List.map_eq_cons_iff.1 hm'
    obtain ⟨j, m'', rfl, rfl, hm'''⟩ := List.map_eq_cons_iff.1 hm''
    obtain ⟨l, m₂, rfl, rfl, rfl⟩ := List.map_eq_cons_iff.1 hm'''
    have := Rel.braid (P := P.comap f) _ m₁ m₂ i j l hm
    rcases eq_or_ne i l with rfl | hil
    · simpa [KLRParameters.comap] using this
    · simpa [hil, f.injective.ne hil] using this

/-- The values of the generators in the algebra of the image weight. -/
def relabelGen (g : Gen ν) : KLRAlgebra P ν' := mk P ν' (ι k (genEquiv f h g))

/-- The values of the generators in the algebra of the smaller set of colours. -/
def unlabelGen (g : Gen ν') : KLRAlgebra (P.comap f) ν :=
  mk (P.comap f) ν (ι k ((genEquiv f h).symm g))

lemma lift_relabelGen (b : FreeAlgebra k (Gen ν)) : FreeAlgebra.lift k (relabelGen P f h) b =
    mk P ν' (FreeAlgebra.lift k (ι k ∘ genEquiv f h) b) :=
  (DFunLike.congr_fun (FreeAlgebra.hom_ext (funext fun g => by simp [relabelGen]) :
    FreeAlgebra.lift k (relabelGen P f h) =
      (mk P ν').comp (FreeAlgebra.lift k (ι k ∘ genEquiv f h))) b)

lemma lift_unlabelGen (b : FreeAlgebra k (Gen ν')) : FreeAlgebra.lift k (unlabelGen P f h) b =
    mk (P.comap f) ν (FreeAlgebra.lift k (ι k ∘ (genEquiv f h).symm) b) :=
  (DFunLike.congr_fun (FreeAlgebra.hom_ext (funext fun g => by simp [unlabelGen]) :
    FreeAlgebra.lift k (unlabelGen P f h) =
      (mk (P.comap f) ν).comp (FreeAlgebra.lift k (ι k ∘ (genEquiv f h).symm))) b)

/-- The KLR algebra of a weight over pulled back parameters is that of the image of the weight. -/
def relabel : KLRAlgebra (P.comap f) ν ≃ₐ[k] KLRAlgebra P ν' :=
  AlgEquiv.ofAlgHom
    (lift (relabelGen P f h) fun _ _ hr => by
      rw [lift_relabelGen, lift_relabelGen]; exact mk_rel P ν' (rel_genEquiv P f h hr))
    (lift (unlabelGen P f h) fun _ _ hr => by
      rw [lift_unlabelGen, lift_unlabelGen]
      exact mk_rel (P.comap f) ν (rel_genEquiv_symm P f h hr))
    (algHom_ext (fun s => by simp [relabelGen, unlabelGen, e])
      (fun a => by simp [relabelGen, unlabelGen, x]) fun a => by simp [relabelGen, unlabelGen, tau])
    (algHom_ext (fun s => by simp [relabelGen, unlabelGen, e])
      (fun a => by simp [relabelGen, unlabelGen, x]) fun a => by simp [relabelGen, unlabelGen, tau])

/-- The isomorphism on a generator. -/
lemma relabel_mk (g : Gen ν) :
    relabel P f h (mk (P.comap f) ν (ι k g)) = mk P ν' (ι k (genEquiv f h g)) :=
  lift_mk _ _ g

@[simp] lemma relabel_e (s : Seq ν) :
    relabel P f h (e (P.comap f) s) = e P (seqEquiv f h s) := relabel_mk P f h _

@[simp] lemma relabel_x (a : ℕ) : relabel P f h (x (P.comap f) ν a) = x P ν' a :=
  relabel_mk P f h _

@[simp] lemma relabel_tau (a : ℕ) : relabel P f h (tau (P.comap f) ν a) = tau P ν' a :=
  relabel_mk P f h _

end KLR

end Canon

end
