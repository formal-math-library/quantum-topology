/-
The simple constituents of polynomial representations of a monoid of matrices.
-/
import Canon.Lemmas.PolynomialRep.GrowthDimension

/-!
# Constituents of polynomial representations

* `FDRep.IsPolynomial.traceHom`: the trace at an element as a ring homomorphism on the
  Grothendieck ring of the polynomial representations.
* `FDRep.IsPolynomial.exists_addMonoidHom_eq_one`: an additive function on the ring that is one
  at a given simple class and zero at finitely many other simple classes.
* `FDRep.IsPolynomial.exists_power_eq_add`: every simple polynomial representation is a
  constituent of a power of the vector representation.
* `FDRep.IsPolynomial.apply_eq_one_of_map_eq`: if an isomorphism of representation rings keeps
  the simple classes and sends the vector representation to `V'`, an element that acts trivially
  on `V'` acts trivially on every simple representation.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat Module

universe u v

/-- The trace is additive for an endomorphism of a short exact sequence of vector spaces. -/
theorem LinearMap.trace_eq_add_of_ker_eq_range {k U V W : Type*} [Field k] [AddCommGroup U]
    [Module k U] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    [FiniteDimensional k U] [FiniteDimensional k V] [FiniteDimensional k W]
    (f : U →ₗ[k] V) (g : V →ₗ[k] W) (hf : Function.Injective f) (hg : Function.Surjective g)
    (hker : ker g = range f) (a : Module.End k U) (b : Module.End k V) (c : Module.End k W)
    (hab : ∀ x, f (a x) = b (f x)) (hbc : ∀ x, g (b x) = c (g x)) :
    LinearMap.trace k V b = LinearMap.trace k U a + LinearMap.trace k W c := by
  obtain ⟨s, hs⟩ := LinearMap.exists_rightInverse_of_surjective g (range_eq_top.mpr hg)
  obtain ⟨r, hr⟩ := LinearMap.exists_leftInverse_of_injective f (ker_eq_bot.mpr hf)
  let r' := r ∘ₗ (LinearMap.id - s ∘ₗ g)
  have hsplit : f ∘ₗ r' + s ∘ₗ g = LinearMap.id := by
    refine LinearMap.ext fun x => ?_
    have hx : x - s (g x) ∈ range f := by
      rw [← hker, mem_ker, map_sub, ← comp_apply g s, hs, id_apply, sub_self]
    obtain ⟨u, hu⟩ := hx
    have h : r (f u) = u := LinearMap.congr_fun hr u
    rw [add_apply, comp_apply, comp_apply]
    change f (r (x - s (g x))) + s (g x) = x
    rw [← hu, h, hu, sub_add_cancel]
  have hr' : r' ∘ₗ f = LinearMap.id := by
    refine LinearMap.ext fun x => ?_
    have : g (f x) = 0 := by rw [← mem_ker, hker]; exact mem_range_self f x
    change r (f x - s (g (f x))) = x
    rw [this, map_zero, sub_zero]
    exact LinearMap.congr_fun hr x
  calc LinearMap.trace k V b = LinearMap.trace k V ((b ∘ₗ f) ∘ₗ r') + LinearMap.trace k V (b ∘ₗ s ∘ₗ g) := by
        rw [← map_add, comp_assoc, ← comp_add, hsplit, comp_id]
    _ = LinearMap.trace k U (r' ∘ₗ b ∘ₗ f) + LinearMap.trace k W (g ∘ₗ b ∘ₗ s) := by
        rw [LinearMap.trace_comp_comm' r' (b ∘ₗ f), ← comp_assoc g s b, LinearMap.trace_comp_comm' g (b ∘ₗ s)]
    _ = LinearMap.trace k U a + LinearMap.trace k W c := by
        have h1 : b ∘ₗ f = f ∘ₗ a := LinearMap.ext fun x => (hab x).symm
        have h2 : g ∘ₗ b = c ∘ₗ g := LinearMap.ext hbc
        rw [h1, ← comp_assoc, hr', id_comp, ← comp_assoc, h2, comp_assoc, hs, comp_id]

namespace Representation

variable {k : Type*} [Field k] {G : Type*} [Monoid G] {V W : Type*} [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W]

/-- The product of the coefficient spaces lies in the coefficients of the tensor product. -/
theorem mul_coefficients_le (ρ : Representation k G V) (σ : Representation k G W) [FiniteDimensional k V] [FiniteDimensional k W] :
    ρ.coefficients * σ.coefficients ≤ (ρ.tprod σ).coefficients := by
  rw [Submodule.mul_le]
  rintro _ ⟨φ, rfl⟩ _ ⟨ψ, rfl⟩
  refine ⟨(LinearMap.mul' k k ∘ₗ TensorProduct.map φ ψ) ∘ₗ
    (homTensorHomEquiv k V W V W).symm.toLinearMap, funext fun g => ?_⟩
  change LinearMap.mul' k k (TensorProduct.map φ ψ
    ((homTensorHomEquiv k V W V W).symm (TensorProduct.map (ρ g) (σ g)))) = φ (ρ g) * ψ (σ g)
  have h : (homTensorHomEquiv k V W V W).symm (TensorProduct.map (ρ g) (σ g)) =
      TensorProduct.tmul k (ρ g) (σ g) := by
    rw [LinearEquiv.symm_apply_eq, homTensorHomEquiv_apply]
    rfl
  rw [h, TensorProduct.map_tmul, LinearMap.mul'_apply]

/-- The linear extension of a coefficient to the monoid algebra. -/
theorem sum_coefficientMap (ρ : Representation k G V) (φ : Dual k (Module.End k V))
    (r : MonoidAlgebra k G) :
    (r.coeff.sum fun g c => c * ρ.coefficientMap φ g) = φ (ρ.asAlgebraHom r) := by
  rw [asAlgebraHom_def, MonoidAlgebra.lift_apply, map_finsuppSum]
  simp only [map_smul, smul_eq_mul]
  rfl

/-- An element of the monoid algebra that kills a family of representations kills every
representation whose coefficients are among theirs. -/
theorem asAlgebraHom_eq_zero_of_coefficients_le {T : Type*} {M : T → Type*}
    [∀ t, AddCommGroup (M t)] [∀ t, Module k (M t)] (ρ : ∀ t, Representation k G (M t))
    (σ : Representation k G W) [FiniteDimensional k W]
    (h : σ.coefficients ≤ ⨆ t, (ρ t).coefficients)
    (r : MonoidAlgebra k G) (hr : ∀ t, (ρ t).asAlgebraHom r = 0) : σ.asAlgebraHom r = 0 := by
  refine (Module.forall_dual_apply_eq_zero_iff k _).1 fun φ => ?_
  let L : (G → k) →ₗ[k] k := ∑ g ∈ r.coeff.support, r.coeff g • LinearMap.proj g
  have hL : ∀ f : G → k, L f = r.coeff.sum fun g c => c * f g := fun f => by
    simp [L, Finsupp.sum]
  have hle : ⨆ t, (ρ t).coefficients ≤ LinearMap.ker L := by
    refine iSup_le fun t => ?_
    rintro _ ⟨ψ, rfl⟩
    rw [LinearMap.mem_ker, hL, sum_coefficientMap, hr, map_zero]
  have := hle (h (σ.coefficient_mem φ))
  rw [LinearMap.mem_ker, hL] at this
  exact (σ.sum_coefficientMap φ r).symm.trans this

end Representation

namespace FDRep.IsPolynomial

variable {k : Type u} [Field k] [Infinite k] {G : Type v} [Monoid G] {n : Type} [Fintype n]
  [DecidableEq n] (ι : G →* Matrix n n k)

/-- The trace at an element as a multiplicative function of the isomorphism class of a
polynomial representation. -/
noncomputable def traceSkeleton (g : G) :
    Skeleton (IsPolynomial ι).FullSubcategory →* k where
  toFun := Quotient.lift (fun V => LinearMap.trace k V.obj (V.obj.ρ g)) fun V W ⟨e⟩ => by
    rw [show W.obj.ρ g = _ from FDRep.Iso.conj_ρ ((IsPolynomial ι).ι.mapIso e) g]
    exact (LinearMap.trace_conj' _ _).symm
  map_one' := by
    change LinearMap.trace k k LinearMap.id = 1
    rw [LinearMap.trace_id, Module.finrank_self, Nat.cast_one]
  map_mul' X Y := by
    obtain ⟨V, rfl⟩ : ∃ V, toSkeleton V = X := ⟨X.out, Quotient.out_eq X⟩
    obtain ⟨W, rfl⟩ : ∃ W, toSkeleton W = Y := ⟨Y.out, Quotient.out_eq Y⟩
    rw [← Skeleton.toSkeleton_tensorObj]
    exact LinearMap.trace_tensorProduct' (V.obj.ρ g) (W.obj.ρ g)

/-- The trace at an element as a ring homomorphism on the Grothendieck ring of the polynomial
representations. -/
noncomputable def traceHom (g : G) :
    GrothendieckRing (IsPolynomial ι).FullSubcategory →+* k :=
  RingQuot.lift ⟨(MonoidAlgebra.lift ℤ k (Skeleton (IsPolynomial ι).FullSubcategory)
    (traceSkeleton ι g)).toRingHom, fun a b h => by
      obtain ⟨S, hS, rfl, rfl⟩ := h
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_add, MonoidAlgebra.lift_of]
      have : (IsPolynomial ι).ι.PreservesHomology :=
        { preservesKernels := fun {X Y} f => (IsPolynomial ι).preservesKernels_ι f
          preservesCokernels := fun {X Y} f => (IsPolynomial ι).preservesCokernels_ι f }
      have := (IsPolynomial ι).preservesMonomorphisms_ι_of_isNormalEpiCategory
      have := (IsPolynomial ι).preservesEpimorphisms_ι_of_isNormalMonoCategory
      have := hS.mono_f
      have := hS.epi_g
      obtain ⟨hf, hg, hker⟩ := shortExact_linear (hS.map (IsPolynomial ι).ι)
      exact LinearMap.trace_eq_add_of_ker_eq_range _ _ hf hg hker _ _ _
        (fun x => PolynomialRep.fdRep_hom_apply_ρ S.f.hom g x)
        (fun x => PolynomialRep.fdRep_hom_apply_ρ S.g.hom g x)⟩

variable {ι}

/-- The value of the trace homomorphism at the class of a representation. -/
theorem traceHom_mk (g : G) (V : (IsPolynomial ι).FullSubcategory) :
    traceHom ι g (GrothendieckRing.mk V) = LinearMap.trace k V.obj (V.obj.ρ g) :=
  (RingQuot.lift_mkRingHom_apply _ _ _).trans (MonoidAlgebra.lift_of _ _)

/-- The linear extension to the monoid algebra of the traces on the class of a representation
is the trace of its action. -/
theorem sum_traceHom_mk (r : MonoidAlgebra k G) (V : (IsPolynomial ι).FullSubcategory) :
    (r.coeff.sum fun g c => c * traceHom ι g (GrothendieckRing.mk V)) =
      LinearMap.trace k V.obj (Representation.asAlgebraHom V.obj.ρ r) := by
  simp only [traceHom_mk]
  exact Representation.sum_coefficientMap V.obj.ρ (LinearMap.trace k V.obj) r

/-- An intertwining map between simple polynomial representations that are not isomorphic is
zero. -/
theorem linearMap_eq_zero_of_isEmpty_iso (U W : (IsPolynomial ι).FullSubcategory) [Simple U]
    [Simple W] (h : IsEmpty (U ≅ W)) (f : U.obj →ₗ[k] W.obj)
    (hf : ∀ g v, f (U.obj.ρ g v) = W.obj.ρ g (f v)) : f = 0 := by
  obtain ⟨F, hF⟩ := PolynomialRep.exists_fdRep_hom f hf
  by_cases h0 : F = 0
  · rw [← hF, h0]; rfl
  · have := simple_obj U
    have := simple_obj W
    have := isIso_of_hom_simple h0
    exact isEmptyElim ((IsPolynomial ι).isoMk (asIso F) : U ≅ W)

variable [IsAlgClosed k]

/-- Burnside's theorem for finitely many pairwise non-isomorphic simple polynomial
representations. -/
theorem exists_asAlgebraHom_eq {T : Type*} [Finite T] (U : T → (IsPolynomial ι).FullSubcategory)
    (hs : ∀ t, Simple (U t)) (hne : ∀ s t, s ≠ t → IsEmpty (U s ≅ U t))
    (a : ∀ t, Module.End k (U t).obj) :
    ∃ r : MonoidAlgebra k G, ∀ t, Representation.asAlgebraHom (U t).obj.ρ r = a t :=
  Representation.exists_asAlgebraHom_eq (fun t => (U t).obj.ρ)
    (fun t => have := hs t; have := simple_obj (U t); isIrreducible_of_simple _)
    (fun s t f hf hst => have := hs s; have := hs t
      linearMap_eq_zero_of_isEmpty_iso (U s) (U t) (hne s t hst) f hf) a

omit [IsAlgClosed k] in
/-- An endomorphism of trace one of the space of a simple representation. -/
theorem exists_trace_eq_one (W : (IsPolynomial ι).FullSubcategory) [Simple W] :
    ∃ p : Module.End k W.obj, LinearMap.trace k W.obj p = 1 := by
  have hpos : 0 < finrank k W.obj := Nat.pos_of_ne_zero fun h =>
    Simple.not_isZero W (isZero_of_finrank_eq_zero h)
  let B := Module.finBasis k W.obj
  exact ⟨(B.coord ⟨0, hpos⟩).smulRight (B ⟨0, hpos⟩), by simp [LinearMap.trace_smulRight]⟩

/-- Simple polynomial representations with the same class are isomorphic. -/
theorem nonempty_iso_of_mk_eq {U W : (IsPolynomial ι).FullSubcategory} [Simple U] [Simple W]
    (h : GrothendieckRing.mk U = GrothendieckRing.mk W) : Nonempty (U ≅ W) := by
  by_contra hne
  rw [not_nonempty_iff] at hne
  obtain ⟨p, hp⟩ := exists_trace_eq_one U
  obtain ⟨r, hr⟩ := exists_asAlgebraHom_eq (fun b : Bool => cond b U W)
    (fun b => by cases b <;> assumption)
    (fun b c hbc => by
      cases b <;> cases c <;> first | exact absurd rfl hbc | exact hne
                                    | exact ⟨fun e => hne.false e.symm⟩)
    (Pi.single true p)
  have h1 := sum_traceHom_mk r U
  rw [h, sum_traceHom_mk] at h1
  rw [show Representation.asAlgebraHom U.obj.ρ r = p from (hr true).trans (Pi.single_eq_same _ _),
    show Representation.asAlgebraHom W.obj.ρ r = 0 from
      (hr false).trans (Pi.single_eq_of_ne Bool.false_ne_true _), map_zero, hp] at h1
  exact zero_ne_one h1

/-- There is an additive function on the Grothendieck ring that is one at the class of a given
simple representation and zero at finitely many other simple classes. -/
theorem exists_addMonoidHom_eq_one (W : (IsPolynomial ι).FullSubcategory) [Simple W]
    (S : Finset (GrothendieckRing (IsPolynomial ι).FullSubcategory))
    (hS : ∀ b ∈ S, b ∈ GrothendieckRing.simpleClasses (IsPolynomial ι).FullSubcategory)
    (hW : GrothendieckRing.mk W ∉ S) :
    ∃ L : GrothendieckRing (IsPolynomial ι).FullSubcategory →+ k,
      L (GrothendieckRing.mk W) = 1 ∧ ∀ b ∈ S, L b = 0 := by
  classical
  have hU : ∀ b : S, ∃ U : (IsPolynomial ι).FullSubcategory, Simple U ∧
      GrothendieckRing.mk U = b.1 := fun b => by
    obtain ⟨U, hs, hU⟩ := hS b.1 b.2
    exact ⟨U, hs, hU.symm⟩
  choose U hs hU using hU
  obtain ⟨p, hp⟩ := exists_trace_eq_one W
  obtain ⟨r, hr⟩ := exists_asAlgebraHom_eq (fun t : Option S => t.elim W U)
    (fun t => by cases t; exacts [(inferInstance : Simple W), hs _])
    (fun s t hst => ⟨fun e => by
      have h := GrothendieckRing.mk_eq_of_iso e
      rcases s with _ | s <;> rcases t with _ | t
      · exact hst rfl
      · exact hW ((h.trans (hU t)) ▸ t.2)
      · exact hW ((h.symm.trans (hU s)) ▸ s.2)
      · exact hst (congrArg some (Subtype.ext ((hU s).symm.trans (h.trans (hU t)))))⟩)
    (Pi.single none p)
  refine ⟨∑ g ∈ r.coeff.support,
    (AddMonoidHom.mulLeft (r.coeff g)).comp (traceHom ι g).toAddMonoidHom, ?_, ?_⟩
  · rw [AddMonoidHom.finsetSum_apply]
    change (r.coeff.sum fun g c => c * traceHom ι g _) = 1
    rw [sum_traceHom_mk,
      show Representation.asAlgebraHom W.obj.ρ r = p from (hr none).trans (Pi.single_eq_same _ _),
      hp]
  · intro b hb
    rw [← show GrothendieckRing.mk (U ⟨b, hb⟩) = b from hU ⟨b, hb⟩, AddMonoidHom.finsetSum_apply]
    change (r.coeff.sum fun g c => c * traceHom ι g _) = 0
    rw [sum_traceHom_mk, show Representation.asAlgebraHom (U ⟨b, hb⟩).obj.ρ r = 0 from
      (hr (some ⟨b, hb⟩)).trans (Pi.single_eq_of_ne (Option.some_ne_none _) _), map_zero]

/-- A simple class that occurs in a sum of simple classes is one of the summands of every sum of
simple classes with the same value. -/
theorem mk_mem_of_add_sum_eq [CharZero k] (W : (IsPolynomial ι).FullSubcategory) [Simple W]
    (l l' : List (GrothendieckRing (IsPolynomial ι).FullSubcategory))
    (hl : ∀ b ∈ l, b ∈ GrothendieckRing.simpleClasses (IsPolynomial ι).FullSubcategory)
    (hl' : ∀ b ∈ l', b ∈ GrothendieckRing.simpleClasses (IsPolynomial ι).FullSubcategory)
    (h : GrothendieckRing.mk W + l.sum = l'.sum) : GrothendieckRing.mk W ∈ l' := by
  classical
  by_contra hW
  obtain ⟨L, hL, hL0⟩ := exists_addMonoidHom_eq_one W
    ((l ++ l').toFinset.erase (GrothendieckRing.mk W))
    (fun b hb => (List.mem_append.1 (List.mem_toFinset.1 (Finset.mem_of_mem_erase hb))).elim
      (hl b) (hl' b)) (Finset.notMem_erase _ _)
  have h0 : ∀ m : List (GrothendieckRing (IsPolynomial ι).FullSubcategory),
      (∀ b ∈ m, b ∈ l ++ l') → L m.sum = (m.count (GrothendieckRing.mk W) : k) := by
    intro m hm
    induction m with
    | nil => simp
    | cons a m ih =>
      rw [List.sum_cons, map_add, ih fun b hb => hm b (List.mem_cons_of_mem a hb)]
      by_cases ha : a = GrothendieckRing.mk W
      · rw [ha, hL, List.count_cons_self, Nat.cast_add, Nat.cast_one, add_comm]
      · rw [hL0 a (Finset.mem_erase.2
          ⟨ha, List.mem_toFinset.2 (hm a List.mem_cons_self)⟩), List.count_cons_of_ne ha, zero_add]
  have h' := congrArg L h
  rw [map_add, hL, h0 l fun b hb => List.mem_append_left _ hb,
    h0 l' fun b hb => List.mem_append_right _ hb, List.count_eq_zero_of_not_mem hW,
    Nat.cast_zero] at h'
  have : ((1 + l.count (GrothendieckRing.mk W) : ℕ) : k) = 0 := by push_cast; exact h'
  exact absurd (Nat.cast_eq_zero.1 this) (by omega)

/-- A simple representation whose coefficients are among those of finitely many representations
is a constituent of one of them. -/
theorem exists_mk_eq_add (W : (IsPolynomial ι).FullSubcategory) [Simple W] {d : ℕ}
    (P : Fin d → (IsPolynomial ι).FullSubcategory)
    (hW : Representation.coefficients W.obj.ρ ≤ ⨆ j, Representation.coefficients (P j).obj.ρ) :
    ∃ (j : Fin d) (l : List (GrothendieckRing (IsPolynomial ι).FullSubcategory)),
      (∀ b ∈ l, b ∈ GrothendieckRing.simpleClasses (IsPolynomial ι).FullSubcategory) ∧
        GrothendieckRing.mk (P j) = GrothendieckRing.mk W + l.sum := by
  classical
  choose l hl hc hn using fun j => exists_simple_list (P j)
  let cl := fun j => (l j).map GrothendieckRing.mk
  have hcl : ∀ j, ∀ b ∈ cl j,
      b ∈ GrothendieckRing.simpleClasses (IsPolynomial ι).FullSubcategory := by
    intro j b hb
    obtain ⟨U, hU, rfl⟩ := List.mem_map.1 hb
    exact ⟨U, (hl j U hU).1, rfl⟩
  by_cases hmem : ∃ j, GrothendieckRing.mk W ∈ cl j
  · obtain ⟨j, hj⟩ := hmem
    exact ⟨j, (cl j).erase _, fun b hb => hcl j b (List.mem_of_mem_erase hb),
      (hc j).trans (List.sum_erase hj).symm⟩
  exfalso
  push Not at hmem
  let S : Finset (GrothendieckRing (IsPolynomial ι).FullSubcategory) :=
    Finset.univ.biUnion fun j => (cl j).toFinset
  have hU : ∀ b : S, ∃ U : (IsPolynomial ι).FullSubcategory, Simple U ∧
      GrothendieckRing.mk U = b.1 := by
    intro b
    obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.1 b.2
    obtain ⟨U, hs, hU⟩ := hcl j b.1 (List.mem_toFinset.1 hj)
    exact ⟨U, hs, hU.symm⟩
  choose U hs hU using hU
  have hout : ∀ b : S, GrothendieckRing.mk W ≠ b.1 := fun b hb => by
    obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.1 b.2
    exact hmem j (hb ▸ List.mem_toFinset.1 hj)
  obtain ⟨r, hr⟩ := exists_asAlgebraHom_eq (fun t : Option S => t.elim W U)
    (fun t => by cases t; exacts [(inferInstance : Simple W), hs _])
    (fun s t hst => ⟨fun e => by
      have h := GrothendieckRing.mk_eq_of_iso e
      rcases s with _ | s <;> rcases t with _ | t
      · exact hst rfl
      · exact hout t (h.trans (hU t))
      · exact hout s (h.symm.trans (hU s))
      · exact hst (congrArg some (Subtype.ext ((hU s).symm.trans (h.trans (hU t)))))⟩)
    (Pi.single none 1)
  have hnil : ∀ j, IsNilpotent (Representation.asAlgebraHom (P j).obj.ρ r) := by
    intro j
    refine hn j r fun V hV => ?_
    have hb : GrothendieckRing.mk V ∈ S := Finset.mem_biUnion.2
      ⟨j, Finset.mem_univ _, List.mem_toFinset.2 (List.mem_map_of_mem hV)⟩
    have h0 := hr (some ⟨_, hb⟩)
    rw [Pi.single_eq_of_ne (Option.some_ne_none _)] at h0
    have := (hl j V hV).1
    have := hs ⟨_, hb⟩
    have hsV := simple_obj V
    have hsU := simple_obj (U ⟨_, hb⟩)
    obtain ⟨e⟩ : Nonempty ((U ⟨_, hb⟩) ≅ V) := nonempty_iso_of_mk_eq (hU ⟨_, hb⟩)
    refine LinearMap.ext fun v => ?_
    have h1 := hom_asAlgebraHom_apply e.hom.hom r (e.inv.hom.hom.hom.hom v)
    change _ = 0
    have h2 : e.hom.hom.hom.hom.hom (e.inv.hom.hom.hom.hom v) = v :=
      congrArg (fun q : V ⟶ V => q.hom.hom.hom.hom v) e.inv_hom_id
    rw [h2] at h1
    rw [← h1, show Representation.asAlgebraHom (U ⟨_, hb⟩).obj.ρ r = 0 from h0]
    exact map_zero _
  choose m hm using hnil
  have hkill := Representation.asAlgebraHom_eq_zero_of_coefficients_le
    (fun j => (P j).obj.ρ) W.obj.ρ hW (r ^ (∑ j, m j)) fun j => by
      rw [map_pow]
      exact pow_eq_zero_of_le (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ j)) (hm j)
  have h1 : Representation.asAlgebraHom W.obj.ρ r = 1 := (hr none).trans (Pi.single_eq_same _ _)
  rw [map_pow, h1, one_pow] at hkill
  exact Simple.not_isZero W (isZero_of_finrank_eq_zero (by
    have : Subsingleton W.obj := ⟨fun x y => by
      have hx := LinearMap.congr_fun hkill (x - y)
      exact sub_eq_zero.1 hx⟩
    exact Module.finrank_zero_of_subsingleton))

omit [IsAlgClosed k] [Infinite k] in
/-- The entries of the matrices are coefficients of the vector representation. -/
theorem entry_mem_coefficients (i j : n) :
    (fun g => ι g i j) ∈ Representation.coefficients (FDRep.vector ι).ρ := by
  have h := Representation.coefficient_mem (FDRep.vector ι).ρ
    ((LinearMap.proj i : (n → k) →ₗ[k] k) ∘ₗ
      LinearMap.applyₗ (Pi.single j 1 : n → k))
  convert h using 1
  funext g
  change ι g i j = ((ι g).mulVec (Pi.single j 1)) i
  simp

omit [IsAlgClosed k] in
/-- The coefficients of a polynomial representation are combinations of products of the
coefficients of the vector representation. -/
theorem coefficients_le_iSup_pow (W : (IsPolynomial ι).FullSubcategory) :
    Representation.coefficients W.obj.ρ ≤
      ⨆ i : ℕ, Representation.coefficients (FDRep.vector ι).ρ ^ i := by
  let C := Representation.coefficients (FDRep.vector ι).ρ
  have hp : ∀ p : MvPolynomial (n × n) k,
      (fun g => MvPolynomial.eval (Function.uncurry (ι g)) p) ∈ ⨆ i : ℕ, C ^ i := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a =>
      refine le_iSup (fun i : ℕ => C ^ i) 0 ?_
      rw [Submodule.pow_zero, Submodule.one_eq_span, Submodule.mem_span_singleton]
      exact ⟨a, funext fun g => by simp⟩
    | add p q hp hq =>
      simp only [map_add]
      exact add_mem hp hq
    | mul_X p ij hp =>
      simp only [map_mul, MvPolynomial.eval_X]
      have hmul : (⨆ i : ℕ, C ^ i) * C ≤ ⨆ i : ℕ, C ^ i := by
        rw [Submodule.iSup_mul]
        exact iSup_le fun i => (Submodule.pow_succ (M := C) (n := i)).symm.le.trans
          (le_iSup (fun i : ℕ => C ^ i) (i + 1))
      exact hmul (Submodule.mul_mem_mul hp (entry_mem_coefficients ij.1 ij.2))
  rintro _ ⟨φ, rfl⟩
  let b := Module.finBasis k W.obj
  have h : (Representation.coefficientMap W.obj.ρ φ : G → k) =
      ∑ i, ∑ j, φ ((b.coord j).smulRight (b i)) • fun g => b.coord i (W.obj.ρ g (b j)) := by
    funext g
    have hρ : W.obj.ρ g =
        ∑ i, ∑ j, b.coord i (W.obj.ρ g (b j)) • (b.coord j).smulRight (b i) := by
      refine b.ext fun l => ?_
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.smulRight_apply,
        Basis.coord_apply, Basis.repr_self, Finsupp.single_apply, ite_smul, one_smul, zero_smul,
        smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      exact (b.sum_repr _).symm
    change φ (W.obj.ρ g) = _
    conv_lhs => rw [hρ]
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
  rw [h]
  refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
  obtain ⟨p, hp'⟩ := W.property (b j) (b.coord i)
  convert hp p using 1
  exact funext hp'

omit [IsAlgClosed k] in
/-- The powers of the coefficient space lie in the coefficient spaces of powers. -/
theorem exists_power_ge (V : (IsPolynomial ι).FullSubcategory) (i : ℕ) :
    ∃ P : (IsPolynomial ι).FullSubcategory, GrothendieckRing.mk P = GrothendieckRing.mk V ^ i ∧
      Representation.coefficients V.obj.ρ ^ i ≤ Representation.coefficients P.obj.ρ := by
  induction i with
  | zero =>
    refine ⟨𝟙_ _, by rw [GrothendieckRing.mk_unit, pow_zero], ?_⟩
    rw [Submodule.pow_zero, Submodule.one_eq_span, Submodule.span_singleton_le_iff_mem]
    refine ⟨LinearMap.applyₗ (1 : k), funext fun g => ?_⟩
    rfl
  | succ i ih =>
    obtain ⟨P, hP, hc⟩ := ih
    refine ⟨P ⊗ V, by rw [GrothendieckRing.mk_tensor, hP, pow_succ], ?_⟩
    rw [Submodule.pow_succ]
    exact (mul_le_mul' hc le_rfl).trans
      (Representation.mul_coefficients_le P.obj.ρ V.obj.ρ)

/-- Every simple polynomial representation is a constituent of a power of the vector
representation. -/
theorem exists_power_eq_add (W : (IsPolynomial ι).FullSubcategory) [Simple W] :
    ∃ (i : ℕ) (l : List (GrothendieckRing (IsPolynomial ι).FullSubcategory)),
      (∀ b ∈ l, b ∈ GrothendieckRing.simpleClasses (IsPolynomial ι).FullSubcategory) ∧
        GrothendieckRing.mk (⟨FDRep.vector ι, isPolynomial_vector ι⟩ :
          (IsPolynomial ι).FullSubcategory) ^ i = GrothendieckRing.mk W + l.sum := by
  classical
  let V : (IsPolynomial ι).FullSubcategory := ⟨FDRep.vector ι, isPolynomial_vector ι⟩
  choose P hP hc using exists_power_ge V
  have hle : Representation.coefficients W.obj.ρ ≤
      ⨆ i : ℕ, Representation.coefficients (P i).obj.ρ :=
    (coefficients_le_iSup_pow W).trans (iSup_mono hc)
  obtain ⟨f, hf⟩ := Representation.exists_coefficients_eq_span W.obj.ρ
  have hfg : (Representation.coefficients W.obj.ρ).FG :=
    hf ▸ Submodule.fg_span (Set.finite_range f)
  obtain ⟨s, hs⟩ :=
    CompleteLattice.IsCompactElement.exists_finset_of_le_iSup (Submodule k (G → k))
      ((Submodule.fg_iff_compact _).1 hfg) _ hle
  have hle' : Representation.coefficients W.obj.ρ ≤
      ⨆ j : Fin (s.sup id + 1), Representation.coefficients (P j).obj.ρ :=
    hs.trans (iSup₂_le fun i hi => le_iSup
      (fun j : Fin (s.sup id + 1) => Representation.coefficients (P j).obj.ρ)
      ⟨i, Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)⟩)
  obtain ⟨j, l, hl, hj⟩ := exists_mk_eq_add W (fun j : Fin (s.sup id + 1) => P j) hle'
  exact ⟨j, l, hl, (hP j).symm.trans hj⟩

variable {G' : Type v} [Monoid G'] {n' : Type} [Fintype n'] [DecidableEq n']
  {ι' : G' →* Matrix n' n' k}

/-- **Faithfulness of the image of the vector representation.**  If a ring isomorphism keeps
the simple classes and sends the vector representation to `V'`, an element that acts trivially
on `V'` acts trivially on every simple representation of the target. -/
theorem apply_eq_one_of_map_eq [CharZero k]
    (σ : GrothendieckRing (IsPolynomial ι).FullSubcategory ≃+*
      GrothendieckRing (IsPolynomial ι').FullSubcategory)
    (hσ : σ '' GrothendieckRing.simpleClasses (IsPolynomial ι).FullSubcategory =
      GrothendieckRing.simpleClasses (IsPolynomial ι').FullSubcategory)
    (V' : (IsPolynomial ι').FullSubcategory)
    (hV : σ (GrothendieckRing.mk ⟨FDRep.vector ι, isPolynomial_vector ι⟩) =
      GrothendieckRing.mk V') (g : G') (hg : V'.obj.ρ g = 1)
    (W : (IsPolynomial ι').FullSubcategory) [Simple W] : W.obj.ρ g = 1 := by
  classical
  obtain ⟨a, ⟨U, hU, rfl⟩, ha⟩ : GrothendieckRing.mk W ∈
      σ '' GrothendieckRing.simpleClasses (IsPolynomial ι).FullSubcategory :=
    hσ ▸ ⟨W, inferInstance, rfl⟩
  obtain ⟨i, l, hl, hi⟩ := exists_power_eq_add U
  obtain ⟨P, hP, hcP⟩ := exists_power V' i
  obtain ⟨m, hm, hsum, -⟩ := exists_simple_list P
  have h : GrothendieckRing.mk W + (l.map σ).sum = (m.map GrothendieckRing.mk).sum := by
    rw [← hsum, hP, ← hV, ← map_pow, hi, map_add, ha, map_list_sum]
  have hmem := mk_mem_of_add_sum_eq W (l.map σ) (m.map GrothendieckRing.mk)
    (fun b hb => by
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hb
      exact hσ ▸ Set.mem_image_of_mem σ (hl c hc))
    (fun b hb => by
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hb
      exact ⟨c, (hm c hc).1, rfl⟩) h
  obtain ⟨U', hU', hWU'⟩ := List.mem_map.1 hmem
  let E : Submodule k (G' → k) :=
    LinearMap.ker ((LinearMap.proj g : (G' → k) →ₗ[k] k) - LinearMap.proj 1)
  have hE : Representation.coefficients V'.obj.ρ ≤ E := by
    rintro _ ⟨φ, rfl⟩
    change φ (V'.obj.ρ g) - φ (V'.obj.ρ 1) = 0
    rw [hg, map_one V'.obj.ρ, sub_self]
  have hpow : ∀ i : ℕ, Representation.coefficients V'.obj.ρ ^ i ≤ E := by
    intro i
    induction i with
    | zero =>
      rw [Submodule.pow_zero, Submodule.one_eq_span, Submodule.span_singleton_le_iff_mem]
      exact sub_self _
    | succ i ih =>
      rw [Submodule.pow_succ]
      refine (mul_le_mul' ih hE).trans (Submodule.mul_le.2 fun f hf f' hf' => ?_)
      have h1 : f g = f 1 := sub_eq_zero.1 hf
      have h2 : f' g = f' 1 := sub_eq_zero.1 hf'
      change f g * f' g - f 1 * f' 1 = 0
      rw [h1, h2, sub_self]
  have hone : U'.obj.ρ g = 1 := by
    refine sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff k _).1 fun φ => ?_)
    have h := hpow i (hcP ((hm U' hU').2 (Representation.coefficient_mem U'.obj.ρ φ)))
    change φ (U'.obj.ρ g) - φ (U'.obj.ρ 1) = 0 at h
    rwa [map_one, ← map_sub] at h
  have := (hm U' hU').1
  obtain ⟨e⟩ := nonempty_iso_of_mk_eq hWU'
  rw [show W.obj.ρ g = _ from FDRep.Iso.conj_ρ ((IsPolynomial ι').ι.mapIso e) g,
    show ((IsPolynomial ι').ι.obj U').ρ g = 1 from hone]
  exact LinearEquiv.conj_id _

end FDRep.IsPolynomial
