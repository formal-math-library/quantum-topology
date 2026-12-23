/-
Linking transports of two disjoint families of bands taken together.
-/
import Canon.Lemmas.Covering.TransportTube
import Canon.Lemmas.FundamentalGroup.CocycleTransport
import Canon.Lemmas.Skein.LinkingSign.Defs

/-!
# Linking transports of two disjoint families of bands

Let `b` and `b'` be two families of bands whose centre lines do not meet, with linking
transports `τ` and `τ'`.  On the complement of all the centre lines the product of the
restrictions of `τ` and `τ'` is a linking transport of the two families taken together, and its
push-off sign is the product of the push-off signs of `τ` and `τ'` and of the values of each
transport on the upper edges of the bands of the other family.

## Main results

* `PathTransport.exists_comap_inclusion_eq_of_mul`: a path transport `τ` on an open set `S`
  extends to a larger set `T` if, away from a closed set `K` which does not meet `T \ S`, its
  product with a transport on the complement of `K` extends.
* `Skein.IsLinkingTransport.append`: the product of two linking transports is a linking
  transport of the two families taken together.
* `Skein.IsBandFamily.pushOffSign_append`: its push-off sign.
* `Skein.IsBandFamily.prod_levelLoop_append`, `Skein.IsBandFamily.isNull_append_iff`: the centre
  lines of the two families taken together.
-/

open Set

open scoped Manifold ContDiff

universe u v

/-- **Extension of a factor.**  Let `S ⊆ T` be subsets of a space with `S` open, and `K` a
closed set which does not meet `T \ S`.  Let `τ` be a path transport on `S` and `κ` one on the
complement of `K`, with values in a commutative group.  If a path transport `ρ'`, on a set `W`
which contains `T \ K`, satisfies `ρ' * κ = τ` on the paths inside `S`, `W` and the complement
of `K`, then `τ` is the restriction of a path transport on `T`. -/
theorem PathTransport.exists_comap_inclusion_eq_of_mul {X : Type u} [TopologicalSpace X]
    {A : Type v} [CommGroup A] {S T K W : Set X} (hST : S ⊆ T) (hS : IsOpen S)
    (hK : IsClosed K) (hcov : ∀ x ∈ T, x ∉ S → x ∉ K) (hW : ∀ x ∈ T, x ∉ K → x ∈ W)
    (τ : PathTransport ↥S A) (κ : PathTransport ↥Kᶜ A) (ρ' : PathTransport ↥W A)
    (h : ∀ {x y : X} (p : Path x y) (hpS : ∀ t, p t ∈ S) (hpK : ∀ t, p t ∈ Kᶜ)
      (hpW : ∀ t, p t ∈ W),
      ρ'.toFun (p.subtypeMk hpW) * κ.toFun (p.subtypeMk hpK) = τ.toFun (p.subtypeMk hpS)) :
    ∃ ρ : PathTransport ↥T A, ρ.comap ⟨inclusion hST, continuous_inclusion hST⟩ = τ := by
  let U : Set ↥T := {x | (x : X) ∈ S}
  let V : Set ↥T := {x | (x : X) ∉ K}
  have hU : IsOpen U := hS.preimage continuous_subtype_val
  have hV : IsOpen V := hK.isOpen_compl.preimage continuous_subtype_val
  have hUV : U ∪ V = univ := eq_univ_of_forall fun x => by
    by_cases hx : (x : X) ∈ S
    · exact Or.inl hx
    · exact Or.inr (hcov x x.2 hx)
  let fU : C(↥U, ↥S) := ⟨fun x => ⟨x.1.1, x.2⟩,
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
  let fK : C(↥V, ↥Kᶜ) := ⟨fun x => ⟨x.1.1, x.2⟩,
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
  let fW : C(↥V, ↥W) := ⟨fun x => ⟨x.1.1, hW x.1.1 x.1.2 x.2⟩,
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
  obtain ⟨ρ, ⟨h1, -⟩, -⟩ := PathTransport.existsUnique_of_isOpen_union hU hV hUV (τ.comap fU)
    ((ρ'.comap fW).mul (κ.comap fK)) (fun {a c} p hp hp' => by
      have e := h (p.map continuous_subtype_val) (fun t => hp t) (fun t => hp' t)
        (fun t => hW _ (p t).2 (hp' t))
      change τ.toFun ((p.subtypeMk hp).map fU.continuous) =
        ρ'.toFun ((p.subtypeMk hp').map fW.continuous) *
          κ.toFun ((p.subtypeMk hp').map fK.continuous)
      rw [τ.toFun_congr ((p.subtypeMk hp).map fU.continuous)
        ((p.map continuous_subtype_val).subtypeMk fun t => hp t) fun _ => rfl, ← e]
      exact congrArg₂ _ (ρ'.toFun_congr _ _ fun _ => rfl) (κ.toFun_congr _ _ fun _ => rfl))
  refine ⟨ρ, PathTransport.ext' fun {x y} γ => ?_⟩
  have hγU : ∀ t, (γ.map (continuous_inclusion hST)) t ∈ U := fun t => (γ t).2
  have e : (ρ.comap ⟨Subtype.val, continuous_subtype_val⟩).toFun
      ((γ.map (continuous_inclusion hST)).subtypeMk hγU) =
      (τ.comap fU).toFun ((γ.map (continuous_inclusion hST)).subtypeMk hγU) :=
    congrArg (fun θ : PathTransport ↥U A =>
      θ.toFun ((γ.map (continuous_inclusion hST)).subtypeMk hγU)) h1
  calc (ρ.comap ⟨inclusion hST, continuous_inclusion hST⟩).toFun γ
      = (ρ.comap ⟨Subtype.val, continuous_subtype_val⟩).toFun
          ((γ.map (continuous_inclusion hST)).subtypeMk hγU) := ρ.toFun_congr _ _ fun _ => rfl
    _ = (τ.comap fU).toFun ((γ.map (continuous_inclusion hST)).subtypeMk hγU) := e
    _ = τ.toFun γ := τ.toFun_congr _ _ fun _ => rfl

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M] [ChartedSpace H M] {n n' : ℕ}
  {b : Fin n → ℝ × ℝ → M} {b' : Fin n' → ℝ × ℝ → M}

omit [TopologicalSpace M] in
/-- The centre lines of two families of bands taken together. -/
theorem coreSet_append (b : Fin n → ℝ × ℝ → M) (b' : Fin n' → ℝ × ℝ → M) :
    coreSet (Fin.append b b') = coreSet b ∪ coreSet b' := by
  ext x
  constructor
  · rintro ⟨i, s, h⟩
    induction i using Fin.addCases with
    | left i => rw [Fin.append_left] at h; exact Or.inl ⟨i, s, h⟩
    | right j => rw [Fin.append_right] at h; exact Or.inr ⟨j, s, h⟩
  · rintro (⟨i, s, h⟩ | ⟨j, s, h⟩)
    · exact ⟨Fin.castAdd n' i, s, by rw [Fin.append_left]; exact h⟩
    · exact ⟨Fin.natAdd n j, s, by rw [Fin.append_right]; exact h⟩

omit [TopologicalSpace M] in
/-- A point on one of the centre lines of two families of bands taken together, other than the
`i`-th of the first family, is on a centre line of the first family other than the `i`-th or on
a centre line of the second family. -/
theorem mem_coreSetOff_append_castAdd {i : Fin n} {x : M}
    (hx : x ∈ coreSetOff (Fin.append b b') (Fin.castAdd n' i)) :
    x ∈ coreSetOff b i ∨ x ∈ coreSet b' := by
  obtain ⟨k, s, hk, h⟩ := hx
  induction k using Fin.addCases with
  | left k =>
    rw [Fin.append_left] at h
    exact Or.inl ⟨k, s, fun e => hk (congrArg _ e), h⟩
  | right j =>
    rw [Fin.append_right] at h
    exact Or.inr ⟨j, s, h⟩

omit [TopologicalSpace M] in
/-- A point on one of the centre lines of two families of bands taken together, other than the
`j`-th of the second family, is on a centre line of the first family or on a centre line of the
second family other than the `j`-th. -/
theorem mem_coreSetOff_append_natAdd {j : Fin n'} {x : M}
    (hx : x ∈ coreSetOff (Fin.append b b') (Fin.natAdd n j)) :
    x ∈ coreSet b ∨ x ∈ coreSetOff b' j := by
  obtain ⟨k, s, hk, h⟩ := hx
  induction k using Fin.addCases with
  | left k =>
    rw [Fin.append_left] at h
    exact Or.inl ⟨k, s, h⟩
  | right k =>
    rw [Fin.append_right] at h
    exact Or.inr ⟨k, s, fun e => hk (congrArg _ e), h⟩

omit [TopologicalSpace M] in
/-- The centre lines of the first of two families of bands are centre lines of the two families
taken together other than the `j`-th of the second family. -/
theorem coreSet_subset_coreSetOff_append_natAdd (b : Fin n → ℝ × ℝ → M)
    (b' : Fin n' → ℝ × ℝ → M) (j : Fin n') :
    coreSet b ⊆ coreSetOff (Fin.append b b') (Fin.natAdd n j) := by
  rintro x ⟨i, s, h⟩
  refine ⟨Fin.castAdd n' i, s, fun e => ?_, by rw [Fin.append_left]; exact h⟩
  have e' := congrArg Fin.val e
  rw [Fin.val_castAdd, Fin.val_natAdd] at e'
  exact absurd i.2 (by omega)

omit [TopologicalSpace M] in
/-- The centre lines of the second of two families of bands other than the `j`-th are centre
lines of the two families taken together other than the `j`-th of the second family. -/
theorem coreSetOff_subset_coreSetOff_append_natAdd (b : Fin n → ℝ × ℝ → M)
    (b' : Fin n' → ℝ × ℝ → M) (j : Fin n') :
    coreSetOff b' j ⊆ coreSetOff (Fin.append b b') (Fin.natAdd n j) := by
  rintro x ⟨k, s, hk, h⟩
  exact ⟨Fin.natAdd n k, s, fun e => hk (Fin.natAdd_injective _ _ e),
    by rw [Fin.append_right]; exact h⟩

/-- The inclusion of the complement of the centre lines of two families of bands taken together
into the complement of the centre lines of the first family. -/
def coreComplAppendLeft (b : Fin n → ℝ × ℝ → M) (b' : Fin n' → ℝ × ℝ → M) :
    C(↥(coreSet (Fin.append b b'))ᶜ, ↥(coreSet b)ᶜ) :=
  ⟨Set.inclusion (compl_subset_compl.2 fun _ hx => by
    rw [coreSet_append]
    exact Or.inl hx), continuous_inclusion _⟩

/-- The inclusion of the complement of the centre lines of two families of bands taken together
into the complement of the centre lines of the second family. -/
def coreComplAppendRight (b : Fin n → ℝ × ℝ → M) (b' : Fin n' → ℝ × ℝ → M) :
    C(↥(coreSet (Fin.append b b'))ᶜ, ↥(coreSet b')ᶜ) :=
  ⟨Set.inclusion (compl_subset_compl.2 fun _ hx => by
    rw [coreSet_append]
    exact Or.inr hx), continuous_inclusion _⟩

/-- **The product of two linking transports.**  Let `b` and `b'` be two families of bands in a
Hausdorff manifold whose centre lines do not meet, with linking transports `τ` and `τ'`.  The
product of the restrictions of `τ` and `τ'` to the complement of all the centre lines is a
linking transport of the two families taken together. -/
theorem IsLinkingTransport.append [T2Space M] (hb : IsBandFamily I b)
    (hb' : IsBandFamily I b') (hd : Disjoint (coreSet b) (coreSet b'))
    {τ : PathTransport ↥(coreSet b)ᶜ ℤˣ} {τ' : PathTransport ↥(coreSet b')ᶜ ℤˣ}
    (hτ : IsLinkingTransport b τ) (hτ' : IsLinkingTransport b' τ') :
    IsLinkingTransport (Fin.append b b')
      ((τ.comap (coreComplAppendLeft b b')).mul (τ'.comap (coreComplAppendRight b b'))) := by
  -- the value of the product on a path off all the centre lines
  have hmul : ∀ {x y : M} (p : Path x y) (hp : ∀ t, p t ∈ (coreSet b)ᶜ)
      (hp' : ∀ t, p t ∈ (coreSet b')ᶜ) (hpp : ∀ t, p t ∈ (coreSet (Fin.append b b'))ᶜ),
      ((τ.comap (coreComplAppendLeft b b')).mul (τ'.comap (coreComplAppendRight b b'))).toFun
        (p.subtypeMk hpp) = τ.toFun (p.subtypeMk hp) * τ'.toFun (p.subtypeMk hp') :=
    fun p hp hp' hpp => (PathTransport.mul_toFun _ _ _).trans
      (congrArg₂ (fun a c : ℤˣ => a * c) (τ.toFun_congr _ _ fun _ => rfl)
        (τ'.toFun_congr _ _ fun _ => rfl))
  have hboth : ∀ {x y : M} (p : Path x y), (∀ t, p t ∈ (coreSet b)ᶜ) →
      (∀ t, p t ∈ (coreSet b')ᶜ) → ∀ t, p t ∈ (coreSet (Fin.append b b'))ᶜ := by
    intro x y p hp hp' t
    rw [coreSet_append]
    exact fun h => h.elim (hp t) (hp' t)
  intro k
  induction k using Fin.addCases with
  | left i =>
    rintro ⟨ρ', hρ⟩
    refine hτ i (PathTransport.exists_comap_inclusion_eq_of_mul
      (compl_subset_compl.2 (coreSetOff_subset_coreSet b i)) hb.isClosed_coreSet.isOpen_compl
      hb'.isClosed_coreSet (fun x _ hx => Set.disjoint_left.1 hd (not_not.1 hx))
      (fun x hx hx' h => (mem_coreSetOff_append_castAdd h).elim hx hx') τ τ' ρ' ?_)
    intro x y p hpS hpK hpW
    have e := (PathTransport.comap_inclusion_eq_iff
      (compl_subset_compl.2 (coreSetOff_subset_coreSet _ _)) ρ' _).1 hρ p (hboth p hpS hpK)
    rw [hmul p hpS hpK] at e
    rw [ρ'.toFun_congr (p.subtypeMk hpW) _ fun _ => rfl, e, mul_assoc, Int.units_mul_self,
      mul_one]
  | right j =>
    rintro ⟨ρ', hρ⟩
    refine hτ' j (PathTransport.exists_comap_inclusion_eq_of_mul
      (compl_subset_compl.2 (coreSetOff_subset_coreSet b' j)) hb'.isClosed_coreSet.isOpen_compl
      hb.isClosed_coreSet (fun x _ hx => Set.disjoint_right.1 hd (not_not.1 hx))
      (fun x hx hx' h => (mem_coreSetOff_append_natAdd h).elim hx' hx) τ' τ ρ' ?_)
    intro x y p hpS hpK hpW
    have e := (PathTransport.comap_inclusion_eq_iff
      (compl_subset_compl.2 (coreSetOff_subset_coreSet _ _)) ρ' _).1 hρ p (hboth p hpK hpS)
    rw [hmul p hpK hpS] at e
    rw [ρ'.toFun_congr (p.subtypeMk hpW) _ fun _ => rfl, e, mul_comm (τ.toFun _), mul_assoc,
      Int.units_mul_self, mul_one]

/-- **The push-off sign of a product.**  For two families of bands `b` and `b'` taken together,
the push-off sign of the product of the restrictions of two transports `τ` and `τ'`, on the
complements of the centre lines of `b` and of `b'`, is the product of the push-off signs of `τ`
and of `τ'`, of the values of `τ'` on the upper edges of the bands of `b` and of the values of
`τ` on the upper edges of the bands of `b'`. -/
theorem IsBandFamily.pushOffSign_append (hb : IsBandFamily I b) (hb' : IsBandFamily I b')
    (happ : IsBandFamily I (Fin.append b b')) (τ : PathTransport ↥(coreSet b)ᶜ ℤˣ)
    (τ' : PathTransport ↥(coreSet b')ᶜ ℤˣ) {y : Fin n → ↥(coreSet b')ᶜ}
    (g : ∀ i, Path (y i) (y i)) (hg : ∀ i (s : unitInterval), (g i s : M) = b i (s, 1))
    {y' : Fin n' → ↥(coreSet b)ᶜ} (g' : ∀ j, Path (y' j) (y' j))
    (hg' : ∀ j (s : unitInterval), (g' j s : M) = b' j (s, 1)) :
    happ.pushOffSign
        ((τ.comap (coreComplAppendLeft b b')).mul (τ'.comap (coreComplAppendRight b b'))) =
      hb.pushOffSign τ * hb'.pushOffSign τ' * (∏ i, τ'.toFun (g i)) * ∏ j, τ.toFun (g' j) := by
  have h1 : ∀ i, ((τ.comap (coreComplAppendLeft b b')).mul
      (τ'.comap (coreComplAppendRight b b'))).toFun (happ.edgeLoop (Fin.castAdd n' i)) =
      τ.toFun (hb.edgeLoop i) * τ'.toFun (g i) := fun i =>
    (PathTransport.mul_toFun _ _ _).trans (congrArg₂ (fun a c : ℤˣ => a * c)
      (τ.toFun_congr ((happ.edgeLoop (Fin.castAdd n' i)).map
          (coreComplAppendLeft b b').continuous) (hb.edgeLoop i) fun s => Subtype.ext (by
        change Fin.append b b' (Fin.castAdd n' i) (s, 1) = b i (s, 1)
        rw [Fin.append_left]))
      (τ'.toFun_congr ((happ.edgeLoop (Fin.castAdd n' i)).map
          (coreComplAppendRight b b').continuous) (g i) fun s => Subtype.ext (by
        change Fin.append b b' (Fin.castAdd n' i) (s, 1) = (g i s : M)
        rw [Fin.append_left, hg])))
  have h2 : ∀ j, ((τ.comap (coreComplAppendLeft b b')).mul
      (τ'.comap (coreComplAppendRight b b'))).toFun (happ.edgeLoop (Fin.natAdd n j)) =
      τ.toFun (g' j) * τ'.toFun (hb'.edgeLoop j) := fun j =>
    (PathTransport.mul_toFun _ _ _).trans (congrArg₂ (fun a c : ℤˣ => a * c)
      (τ.toFun_congr ((happ.edgeLoop (Fin.natAdd n j)).map
          (coreComplAppendLeft b b').continuous) (g' j) fun s => Subtype.ext (by
        change Fin.append b b' (Fin.natAdd n j) (s, 1) = (g' j s : M)
        rw [Fin.append_right, hg']))
      (τ'.toFun_congr ((happ.edgeLoop (Fin.natAdd n j)).map
          (coreComplAppendRight b b').continuous) (hb'.edgeLoop j) fun s => Subtype.ext (by
        change Fin.append b b' (Fin.natAdd n j) (s, 1) = b' j (s, 1)
        rw [Fin.append_right])))
  unfold IsBandFamily.pushOffSign
  rw [Fin.prod_univ_add]
  simp_rw [h1, h2]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  ac_rfl

/-- The product of the values of a path transport of the manifold on the centre lines of two
families of bands taken together is the product of the two products. -/
theorem IsBandFamily.prod_levelLoop_append (hb : IsBandFamily I b) (hb' : IsBandFamily I b')
    (happ : IsBandFamily I (Fin.append b b')) {A : Type*} [CommGroup A]
    (ρ : PathTransport M A) :
    ∏ k, ρ.toFun (happ.levelLoop k 0) =
      (∏ i, ρ.toFun (hb.levelLoop i 0)) * ∏ j, ρ.toFun (hb'.levelLoop j 0) := by
  rw [Fin.prod_univ_add]
  refine congrArg₂ _ (Finset.prod_congr rfl fun i _ => ?_) (Finset.prod_congr rfl fun j _ => ?_)
  · refine ρ.toFun_congr _ _ fun s => ?_
    change Fin.append b b' (Fin.castAdd n' i) (s, 0) = b i (s, 0)
    rw [Fin.append_left]
  · refine ρ.toFun_congr _ _ fun s => ?_
    change Fin.append b b' (Fin.natAdd n j) (s, 0) = b' j (s, 0)
    rw [Fin.append_right]

/-- If the centre lines of the first of two families of bands are null-homologous modulo two,
then the centre lines of the two families taken together are null-homologous modulo two exactly
if those of the second family are. -/
theorem IsBandFamily.isNull_append_iff {hb : IsBandFamily I b} (hnull : hb.IsNull)
    (hb' : IsBandFamily I b') (happ : IsBandFamily I (Fin.append b b')) :
    happ.IsNull ↔ hb'.IsNull := by
  refine forall_congr' fun ρ => ?_
  rw [hb.prod_levelLoop_append hb' happ ρ, hnull ρ, one_mul]

end Skein
