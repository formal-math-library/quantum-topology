/-
The homology of the associated graded complexes of two filtered complexes under one roof.
-/
import Canon.Grid.MinusHomology

/-!
# Associated graded homology through a roof

Let the levels `L i` and `L' i ≤ L i` of an abelian group `C` with a differential be matched, up
to quasi-isomorphism, with levels `M i`, `M' i` of a group `A` by a map `φ : C → A`.  By the five
lemma `φ` is then bijective on the homology of `L i / L' i`.  If `A` is the direct sum of pieces
`p i` that represent the quotients `M i / M' i`, the sum of these homologies is the homology of the
part `d₀` of the differential of `A` that keeps the pieces.  So two such complexes under one roof
`A ← C → B` have isomorphic homology of the parts `d₀`, and the isomorphism commutes with every
operator that `C`, `A` and `B` share and that shifts the pieces.

## Main definitions

* `MixedLemmas.KnotFloer.IsLevelIso`: a map is bijective on the homology of a level.
* `MixedLemmas.KnotFloer.IsGradedPart`: pieces representing the quotients of the levels, and the
  part of the differential that keeps them.

## Main results

* `MixedLemmas.KnotFloer.exists_endHomology_addEquiv_of_roof`: the isomorphism.
-/

open Grid (endHomology)

namespace MixedLemmas.KnotFloer

variable {C A B : Type*} [AddCommGroup C] [AddCommGroup A] [AddCommGroup B]

/-- The map `φ` is bijective from the homology of the level `L` of `C` to that of the level `M` of
`A`: a cycle of `L` whose image bounds in `M` bounds in `L`, and every cycle of `M` is homologous in
`M` to the image of a cycle of `L`. -/
structure IsLevelIso (L : AddSubgroup C) (M : AddSubgroup A) (dC : C →+ C) (dA : A →+ A)
    (φ : C →+ A) : Prop where
  /-- The map carries the level into the level. -/
  mem : ∀ c ∈ L, φ c ∈ M
  /-- The map is injective on homology. -/
  exists_bound : ∀ c ∈ L, dC c = 0 → ∀ a ∈ M, dA a = φ c → ∃ c' ∈ L, dC c' = c
  /-- The map is surjective on homology. -/
  exists_cycle : ∀ a ∈ M, dA a = 0 → ∃ c ∈ L, dC c = 0 ∧ ∃ a' ∈ M, dA a' = φ c - a

section Quotient

variable {L L' : AddSubgroup C} {M M' : AddSubgroup A} {dC : C →+ C} {dA : A →+ A} {φ : C →+ A}

/-- A map that is bijective on the homology of two nested levels is surjective on the homology of
their quotient. -/
theorem exists_relative_cycle (hL : L' ≤ L) (hM : M' ≤ M) (hφ : ∀ c, φ (dC c) = dA (φ c))
    (hdA : ∀ a, dA (dA a) = 0) (h : IsLevelIso L M dC dA φ) (h' : IsLevelIso L' M' dC dA φ)
    {a : A} (ha : a ∈ M) (hda : dA a ∈ M') :
    ∃ c ∈ L, dC c ∈ L' ∧ ∃ b ∈ M, φ c - a - dA b ∈ M' := by
  obtain ⟨c₁, hc₁, hdc₁, b₁, hb₁, hdb₁⟩ := h'.exists_cycle (dA a) hda (hdA a)
  obtain ⟨c₂, hc₂, rfl⟩ := h.exists_bound c₁ (hL hc₁) hdc₁ (b₁ + a) (add_mem (hM hb₁) ha)
    (by rw [map_add, hdb₁, sub_add_cancel])
  obtain ⟨c₃, hc₃, hdc₃, b₃, hb₃, hdb₃⟩ := h.exists_cycle (φ c₂ - a - b₁)
    (sub_mem (sub_mem (h.mem _ hc₂) ha) (hM hb₁)) (by rw [map_sub, map_sub, hdb₁, ← hφ, sub_self])
  refine ⟨c₂ - c₃, sub_mem hc₂ hc₃, by rwa [map_sub, hdc₃, sub_zero], -b₃, neg_mem hb₃, ?_⟩
  have : φ (c₂ - c₃) - a - dA (-b₃) = b₁ := by
    rw [map_sub, map_neg, hdb₃]
    abel
  rwa [this]

/-- A map that is bijective on the homology of two nested levels is injective on the homology of
their quotient. -/
theorem exists_relative_bound (hL : L' ≤ L) (hM : M' ≤ M) (hφ : ∀ c, φ (dC c) = dA (φ c))
    (hdC : ∀ c, dC (dC c) = 0) (hdA : ∀ a, dA (dA a) = 0) (h : IsLevelIso L M dC dA φ)
    (h' : IsLevelIso L' M' dC dA φ) {c : C} (hc : c ∈ L) (hdc : dC c ∈ L') {b : A} (hb : b ∈ M)
    (hcb : φ c - dA b ∈ M') : ∃ e ∈ L, c - dC e ∈ L' := by
  obtain ⟨c', hc', hdc'⟩ := h'.exists_bound (dC c) hdc (hdC c) (φ c - dA b) hcb
    (by rw [map_sub, hdA, sub_zero, hφ])
  obtain ⟨c'', hc'', hdc'', b'', hb'', hdb''⟩ := h'.exists_cycle (φ c - dA b - φ c')
    (sub_mem hcb (h'.mem _ hc')) (by
      rw [map_sub, map_sub, hdA, sub_zero, ← hφ, ← hφ, hdc', sub_self])
  obtain ⟨e, he, hde⟩ := h.exists_bound (c - c' - c'') (sub_mem (sub_mem hc (hL hc')) (hL hc''))
    (by rw [map_sub, map_sub, hdc', hdc'', sub_self, sub_zero]) (b - b'')
    (sub_mem hb (hM hb'')) (by
      rw [map_sub, hdb'', map_sub, map_sub]
      abel)
  refine ⟨e, he, ?_⟩
  have : c - dC e = c' + c'' := by
    rw [hde]
    abel
  rw [this]
  exact add_mem hc' hc''

end Quotient

variable {I : Type*}

/-- The group `A` with the levels `M' i ≤ M i` and the differential `d` is the direct sum of pieces,
the part `p a i` of `a` in the piece `i`, such that the piece `i` represents `M i / M' i`, and `d₀`
is the part of the differential that keeps the pieces. -/
structure IsGradedPart (M M' : I → AddSubgroup A) (d d₀ : A →+ A) (p : A →+ (I →₀ A)) : Prop where
  /-- An element is the sum of its parts. -/
  sum_eq : ∀ a, (p a).sum (fun _ => id) = a
  /-- A part lies in its level. -/
  part_mem : ∀ a i, p a i ∈ M i
  /-- The parts of a part. -/
  part_part : ∀ a i, p (p a i) = Finsupp.single i (p a i)
  /-- In the lower level the part vanishes. -/
  part_eq_zero : ∀ i, ∀ a ∈ M' i, p a i = 0
  /-- An element of the level is its part modulo the lower level. -/
  sub_part_mem : ∀ i, ∀ a ∈ M i, a - p a i ∈ M' i
  /-- The part `d₀` keeps the pieces. -/
  part_map : ∀ a i, p (d₀ a) i = d₀ (p a i)
  /-- On the level `d` is `d₀` modulo the lower level. -/
  map_sub_map_mem : ∀ i, ∀ a ∈ M i, d a - d₀ a ∈ M' i

section Total

variable {L L' : I → AddSubgroup C} {M M' : I → AddSubgroup A} {dC : C →+ C} {dA d₀ : A →+ A}
  {φ : C →+ A} {p : A →+ (I →₀ A)}

/-- The sum of the parts of the images of a family of elements of `C`, the part `i` of the image of
the member `i`. -/
noncomputable def totalPart (φ : C →+ A) (p : A →+ (I →₀ A)) : (I →₀ C) →+ A :=
  Finsupp.liftAddHom fun i => (Finsupp.applyAddHom i).comp (p.comp φ)

/-- The sum of the parts is a finite sum over the support of the family. -/
theorem totalPart_apply (φ : C →+ A) (p : A →+ (I →₀ A)) (z : I →₀ C) :
    totalPart φ p z = ∑ i ∈ z.support, p (φ (z i)) i := rfl

/-- The families of cycles of the quotients `L i / L' i`. -/
def gradedCycles (L L' : I → AddSubgroup C) (dC : C →+ C) : AddSubgroup (I →₀ C) where
  carrier := {z | ∀ i, z i ∈ L i ∧ dC (z i) ∈ L' i}
  zero_mem' i := by simp
  add_mem' hy hz i := ⟨add_mem (hy i).1 (hz i).1, by
    rw [Finsupp.add_apply, map_add]
    exact add_mem (hy i).2 (hz i).2⟩
  neg_mem' hz i := ⟨neg_mem (hz i).1, by
    rw [Finsupp.neg_apply, map_neg]
    exact neg_mem (hz i).2⟩

/-- The parts of the sum of the parts of a family. -/
theorem IsGradedPart.apply_totalPart (hp : IsGradedPart M M' dA d₀ p) (z : I →₀ C) (i : I) :
    p (totalPart φ p z) i = p (φ (z i)) i := by
  classical
  rw [totalPart_apply, map_sum, Finsupp.finsetSum_apply]
  simp only [hp.part_part, Finsupp.single_apply]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [Finsupp.notMem_support_iff.1 h, map_zero, map_zero, Finsupp.zero_apply]

/-- An element that lies in the lower level after subtraction of a boundary has as part the
boundary of a part. -/
theorem IsGradedPart.apply_eq (hp : IsGradedPart M M' dA d₀ p) {i : I} {a b : A} (hb : b ∈ M i)
    (h : a - dA b ∈ M' i) : p a i = d₀ (p b i) := by
  have h1 := hp.part_eq_zero i _ (add_mem h (hp.map_sub_map_mem i b hb))
  rw [sub_add_sub_cancel, map_sub, Finsupp.sub_apply, sub_eq_zero, hp.part_map] at h1
  exact h1

/-- The sum of the parts of the images of a family of cycles is a cycle. -/
theorem IsGradedPart.map_totalPart (hp : IsGradedPart M M' dA d₀ p)
    (hφ : ∀ c, φ (dC c) = dA (φ c)) (hφL : ∀ i, ∀ c ∈ L i, φ c ∈ M i)
    (hφL' : ∀ i, ∀ c ∈ L' i, φ c ∈ M' i) {z : I →₀ C} (hz : z ∈ gradedCycles L L' dC) :
    d₀ (totalPart φ p z) = 0 := by
  rw [totalPart_apply, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  have h := hp.apply_eq (i := i) (a := 0) (hφL i _ (hz i).1) (by
    rw [← hφ, zero_sub]
    exact neg_mem (hφL' i _ (hz i).2))
  rw [← h, map_zero, Finsupp.zero_apply]

/-- Every cycle of the part `d₀` is homologous to the sum of the parts of the images of a family of
cycles. -/
theorem IsGradedPart.exists_totalPart (hp : IsGradedPart M M' dA d₀ p) (hL : ∀ i, L' i ≤ L i)
    (hM : ∀ i, M' i ≤ M i) (hφ : ∀ c, φ (dC c) = dA (φ c)) (hdA : ∀ a, dA (dA a) = 0)
    (h : ∀ i, IsLevelIso (L i) (M i) dC dA φ) (h' : ∀ i, IsLevelIso (L' i) (M' i) dC dA φ) {a : A}
    (ha : d₀ a = 0) : ∃ z ∈ gradedCycles L L' dC, ∃ b, totalPart φ p z - a = d₀ b := by
  classical
  have hex : ∀ i, ∃ c ∈ L i, dC c ∈ L' i ∧ ∃ b ∈ M i, φ c - p a i - dA b ∈ M' i := fun i => by
    refine exists_relative_cycle (hL i) (hM i) hφ hdA (h i) (h' i) (hp.part_mem a i) ?_
    have h1 := hp.map_sub_map_mem i _ (hp.part_mem a i)
    rwa [← hp.part_map, ha, map_zero, Finsupp.zero_apply, sub_zero] at h1
  choose c hc hdc b hb hcb using hex
  refine ⟨∑ i ∈ (p a).support, Finsupp.single i (c i), sum_mem fun i _ j => ?_,
    ∑ i ∈ (p a).support, p (b i) i, ?_⟩
  · rw [Finsupp.single_apply]
    split_ifs with hij
    · subst hij
      exact ⟨hc _, hdc _⟩
    · rw [map_zero]
      exact ⟨zero_mem _, zero_mem _⟩
  · have h1 : totalPart φ p (∑ i ∈ (p a).support, Finsupp.single i (c i)) =
        ∑ i ∈ (p a).support, p (φ (c i)) i := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => Finsupp.liftAddHom_apply_single _ _ _
    have h2 : ∀ i, p (φ (c i)) i = p a i + d₀ (p (b i) i) := fun i => by
      have h3 := hp.apply_eq (hb i) (hcb i)
      rw [map_sub, Finsupp.sub_apply, hp.part_part, Finsupp.single_eq_same] at h3
      rw [← h3, add_sub_cancel]
    rw [h1, Finset.sum_congr rfl fun i _ => h2 i, Finset.sum_add_distrib, map_sum,
      sub_eq_iff_eq_add, add_comm]
    exact congrArg _ (hp.sum_eq a)

/-- A family of cycles is carried to a boundary exactly when all its members bound in their
quotients. -/
theorem IsGradedPart.totalPart_mem_range_iff (hp : IsGradedPart M M' dA d₀ p)
    (hL : ∀ i, L' i ≤ L i) (hM : ∀ i, M' i ≤ M i) (hφ : ∀ c, φ (dC c) = dA (φ c))
    (hdC : ∀ c, dC (dC c) = 0) (hdA : ∀ a, dA (dA a) = 0)
    (h : ∀ i, IsLevelIso (L i) (M i) dC dA φ) (h' : ∀ i, IsLevelIso (L' i) (M' i) dC dA φ)
    {z : I →₀ C} (hz : z ∈ gradedCycles L L' dC) :
    totalPart φ p z ∈ d₀.range ↔ ∀ i, ∃ e ∈ L i, z i - dC e ∈ L' i := by
  constructor
  · rintro ⟨b, hb⟩ i
    refine exists_relative_bound (hL i) (hM i) hφ hdC hdA (h i) (h' i) (hz i).1 (hz i).2
      (hp.part_mem b i) ?_
    have h1 := hp.sub_part_mem i _ ((h i).mem _ (hz i).1)
    have h2 := hp.map_sub_map_mem i _ (hp.part_mem b i)
    rw [← hp.apply_totalPart, ← hb, hp.part_map] at h1
    have h3 := sub_mem h1 h2
    rwa [sub_sub_sub_cancel_right] at h3
  · intro hex
    choose e he hze using hex
    refine ⟨∑ i ∈ z.support, p (φ (e i)) i, ?_⟩
    rw [map_sum, totalPart_apply]
    refine Finset.sum_congr rfl fun i _ => (hp.apply_eq ((h i).mem _ (he i)) ?_).symm
    rw [← hφ, ← map_sub]
    exact (h' i).mem _ (hze i)

/-- The class of the sum of the parts of the images of a family of cycles. -/
theorem IsGradedPart.exists_class {R : Type*} [Ring R] [Module R A] {d₀ : A →ₗ[R] A}
    (hp : IsGradedPart M M' dA d₀.toAddMonoidHom p) (hL : ∀ i, L' i ≤ L i)
    (hM : ∀ i, M' i ≤ M i) (hφ : ∀ c, φ (dC c) = dA (φ c)) (hdC : ∀ c, dC (dC c) = 0)
    (hdA : ∀ a, dA (dA a) = 0) (h : ∀ i, IsLevelIso (L i) (M i) dC dA φ)
    (h' : ∀ i, IsLevelIso (L' i) (M' i) dC dA φ) :
    ∃ f : gradedCycles L L' dC →+ endHomology d₀, Function.Surjective f ∧
      (∀ z, f z = 0 ↔ ∀ i, ∃ e ∈ L i, z.1 i - dC e ∈ L' i) ∧
      ∀ (r : R) (y z : gradedCycles L L' dC), totalPart φ p y = r • totalPart φ p z →
        f y = r • f z := by
  have hker : ∀ z : gradedCycles L L' dC, totalPart φ p z ∈ LinearMap.ker d₀ := fun z =>
    hp.map_totalPart hφ (fun i => (h i).mem) (fun i => (h' i).mem) z.2
  let f : gradedCycles L L' dC →+ endHomology d₀ :=
    (Submodule.mkQ _).toAddMonoidHom.comp
      (((totalPart φ p).comp (AddSubgroup.subtype _)).codRestrict (LinearMap.ker d₀) hker)
  refine ⟨f, fun x => ?_, fun z => ?_, fun r y z hyz => ?_⟩
  · obtain ⟨⟨a, ha⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨z, hz, b, hb⟩ := hp.exists_totalPart hL hM hφ hdA h h' (a := a) ha
    exact ⟨⟨z, hz⟩, (Submodule.Quotient.eq _).2 ⟨b, hb.symm⟩⟩
  · rw [← hp.totalPart_mem_range_iff hL hM hφ hdC hdA h h' z.2]
    exact Submodule.Quotient.mk_eq_zero _
  · exact congrArg (Submodule.Quotient.mk (p := (LinearMap.range d₀).comap
      (LinearMap.ker d₀).subtype)) (Subtype.ext hyz :
        (⟨totalPart φ p y, hker y⟩ : LinearMap.ker d₀) = r • ⟨totalPart φ p z, hker z⟩)

/-- The sum of the parts commutes with an operator that shifts the pieces along `τ`. -/
theorem totalPart_mapDomain (τ : I → I) (u : C →+ C) (v : A →+ A) (hu : ∀ c, φ (u c) = v (φ c))
    (hv : ∀ a i, p (v a) (τ i) = v (p a i)) (z : I →₀ C) :
    totalPart φ p ((z.mapRange u (map_zero u)).mapDomain τ) = v (totalPart φ p z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add y z hy hz =>
    rw [Finsupp.mapRange_add (hf' := map_add u), Finsupp.mapDomain_add, map_add, hy, hz, map_add,
      map_add]
  | single i c =>
    rw [Finsupp.mapRange_single, Finsupp.mapDomain_single]
    simp only [totalPart, Finsupp.liftAddHom_apply_single, AddMonoidHom.comp_apply,
      Finsupp.applyAddHom_apply, hu, hv]

end Total

variable {L L' : I → AddSubgroup C} {M M' : I → AddSubgroup A} {N N' : I → AddSubgroup B}
  {dC : C →+ C} {dA : A →+ A} {dB : B →+ B} {φ : C →+ A} {ψ : C →+ B} {p : A →+ (I →₀ A)}
  {q : B →+ (I →₀ B)}

/-- **Graded homology through a roof.**  If the maps `φ : C → A` and `ψ : C → B` are bijective on
the homology of all levels, and `d₀`, `e₀` are the parts of the differentials of `A` and `B` that
keep their pieces, then the homologies of `d₀` and `e₀` are isomorphic, and the isomorphism
commutes with the operators `r` and `r'` of `A` and `B` if these come from one operator of `C` and
shift the pieces in the same way. -/
theorem exists_endHomology_addEquiv_of_roof {R R' : Type*} [Ring R] [Ring R'] [Module R A]
    [Module R' B] {d₀ : A →ₗ[R] A} {e₀ : B →ₗ[R'] B}
    (hp : IsGradedPart M M' dA d₀.toAddMonoidHom p) (hq : IsGradedPart N N' dB e₀.toAddMonoidHom q)
    (hL : ∀ i, L' i ≤ L i) (hM : ∀ i, M' i ≤ M i) (hN : ∀ i, N' i ≤ N i)
    (hφ : ∀ c, φ (dC c) = dA (φ c)) (hψ : ∀ c, ψ (dC c) = dB (ψ c)) (hdC : ∀ c, dC (dC c) = 0)
    (hdA : ∀ a, dA (dA a) = 0) (hdB : ∀ b, dB (dB b) = 0)
    (hA : ∀ i, IsLevelIso (L i) (M i) dC dA φ) (hA' : ∀ i, IsLevelIso (L' i) (M' i) dC dA φ)
    (hB : ∀ i, IsLevelIso (L i) (N i) dC dB ψ) (hB' : ∀ i, IsLevelIso (L' i) (N' i) dC dB ψ)
    (τ : I ≃ I) (u : C →+ C) (hud : ∀ c, u (dC c) = dC (u c))
    (huL : ∀ i, ∀ c ∈ L i, u c ∈ L (τ i)) (huL' : ∀ i, ∀ c ∈ L' i, u c ∈ L' (τ i)) (r : R) (r' : R')
    (hφu : ∀ c, φ (u c) = r • φ c) (hψu : ∀ c, ψ (u c) = r' • ψ c)
    (hpr : ∀ a i, p (r • a) (τ i) = r • p a i) (hqr : ∀ b i, q (r' • b) (τ i) = r' • q b i) :
    ∃ Φ : endHomology d₀ ≃+ endHomology e₀, ∀ x, Φ (r • x) = r' • Φ x := by
  obtain ⟨f, hf, hfk, hfr⟩ := hp.exists_class hL hM hφ hdC hdA hA hA'
  obtain ⟨g, hg, hgk, hgr⟩ := hq.exists_class hL hN hψ hdC hdB hB hB'
  have hk : f.ker = g.ker := AddSubgroup.ext fun z => (hfk z).trans (hgk z).symm
  let Φ : endHomology d₀ ≃+ endHomology e₀ :=
    (QuotientAddGroup.quotientKerEquivOfSurjective f hf).symm.trans
      ((QuotientAddGroup.quotientAddEquivOfEq hk).trans
        (QuotientAddGroup.quotientKerEquivOfSurjective g hg))
  have hΦ : ∀ z, Φ (f z) = g z := fun z => by
    have h1 : (QuotientAddGroup.quotientKerEquivOfSurjective f hf).symm (f z) =
        (z : gradedCycles L L' dC ⧸ f.ker) := (AddEquiv.symm_apply_eq _).2 rfl
    simp only [Φ, AddEquiv.trans_apply, h1]
    rfl
  refine ⟨Φ, fun x => ?_⟩
  obtain ⟨z, rfl⟩ := hf x
  let y : gradedCycles L L' dC := ⟨(z.1.mapRange u (map_zero u)).mapDomain τ, fun i => by
    obtain ⟨i, rfl⟩ := τ.surjective i
    rw [Finsupp.mapDomain_apply τ.injective, Finsupp.mapRange_apply, ← hud]
    exact ⟨huL i _ (z.2 i).1, huL' i _ (z.2 i).2⟩⟩
  rw [← hfr r y z (totalPart_mapDomain τ u (DistribSMul.toAddMonoidHom A r) hφu hpr z.1), hΦ, hΦ]
  exact hgr r' y z (totalPart_mapDomain τ u (DistribSMul.toAddMonoidHom B r') hψu hqr z.1)

end MixedLemmas.KnotFloer
