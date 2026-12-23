import Canon.Tangle.Higher.Tang
import Canon.Lemmas.Tangle.Higher.Stabilize
import Canon.Lemmas.Bordism.Higher.Cup

/-!
# Unions and translates of framed tangles

Two framed tangles in `ℝ^r × ℝ^e × ℝ^n` with the same intervals and disjoint manifolds have a
union, framed on each part as that part was; and a framed tangle can be translated by a vector
of `ℝ^r`.  Since the image in `ℝ^r` of a tangle is bounded, two tangles can be translated apart
when `r ≥ 1`.  Placing tangles side by side in this way is the operation from which the action
of the little disks operad on the tangles in a disk is made.

## Main definitions

* `HigherTangle.Framing.union`, `HigherTangle.Framing.translate`: the framing of a union of two
  framed subsets, each disjoint from the closure of the other, and of a translate.
* `HigherBord.PBordSimplex.union`, `HigherBord.PBordSimplex.translate`: the union and the
  translates of families of embedded bordisms.
* `HigherTangle.TangSimplex.union`, `HigherTangle.TangSimplex.translate`: the union and the
  translates of simplices of framed tangles.

## Main statements

* `HigherTangle.TangSimplex.existsUnique_union`: the union is the only simplex with the common
  intervals, the union of the manifolds and the two framings.
* `HigherTangle.TangSimplex.translate_zero`, `HigherTangle.TangSimplex.translate_translate`:
  the translations form an action of `ℝ^r`.
* `HigherTangle.TangSimplex.exists_disjoint_translate`: tangles can be translated apart.
-/

open Module

namespace HigherTangle

open HigherBord

section Glue

/-- A function defined by two continuous functions on a clopen set and on its complement is
continuous. -/
theorem continuous_dite_of_isClopen {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} (hA : IsClopen A) [DecidablePred (· ∈ A)] {f : A → Y} {g : ↥Aᶜ → Y}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous fun x => if h : x ∈ A then f ⟨x, h⟩ else g ⟨x, h⟩ := by
  refine continuous_of_cover_nhds (s := fun b : Bool => if b then A else Aᶜ) (fun x => ?_)
    fun b => ?_
  · by_cases hx : x ∈ A
    · exact ⟨true, hA.isOpen.mem_nhds hx⟩
    · exact ⟨false, hA.compl.isOpen.mem_nhds hx⟩
  · cases b
    · rw [continuousOn_iff_continuous_domRestrict]
      have : (Aᶜ).domRestrict (fun x => if h : x ∈ A then f ⟨x, h⟩ else g ⟨x, h⟩) = g := by
        funext x
        exact dif_neg x.2
      simpa [this] using hg
    · rw [continuousOn_iff_continuous_domRestrict]
      have : A.domRestrict (fun x => if h : x ∈ A then f ⟨x, h⟩ else g ⟨x, h⟩) = f := by
        funext x
        exact dif_pos x.2
      simpa [this] using hf

end Glue

section FramingUnion

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Near a point outside the closure of `N`, the union of `M` and `N` is `M`. -/
theorem union_inter_compl_closure (M N : Set E) : M ∩ (closure N)ᶜ = (M ∪ N) ∩ (closure N)ᶜ := by
  ext z
  have : z ∈ N → z ∈ closure N := fun h => subset_closure h
  simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_compl_iff]
  tauto

omit [FiniteDimensional ℝ E] in
/-- The tangent space of a union at a point of `M` outside the closure of `N` is that of `M`. -/
theorem tangentSpace_union_left {M N : Set E} {x : E} (hx : x ∉ closure N) :
    tangentSpace (M ∪ N) x = tangentSpace M x := by
  rw [← tangentSpace_inter_of_isOpen (M := M ∪ N) isClosed_closure.isOpen_compl hx,
    ← union_inter_compl_closure, tangentSpace_inter_of_isOpen isClosed_closure.isOpen_compl hx]

omit [FiniteDimensional ℝ E] in
/-- The tangent space of a union at a point of `N` outside the closure of `M` is that of `N`. -/
theorem tangentSpace_union_right {M N : Set E} {x : E} (hx : x ∉ closure M) :
    tangentSpace (M ∪ N) x = tangentSpace N x := by
  rw [Set.union_comm]
  exact tangentSpace_union_left hx

open Classical in
/-- The union of two framed subsets, each disjoint from the closure of the other, with the same
base plane: the plane at a point of `M` is the plane of the framing of `M`, and the plane at a
point of `N` is the plane of the framing of `N`. -/
noncomputable def Framing.union {c : ℕ} {M N : Set E} {P₀ : Submodule ℝ E}
    (F : Framing (StableFraming.self _) c M P₀) (G : Framing (StableFraming.self _) c N P₀)
    (hMN : ∀ x ∈ M, x ∉ closure N) (hNM : ∀ x ∈ N, x ∉ closure M) :
    Framing (StableFraming.self _) c (M ∪ N) P₀ :=
  Framing.ofEuclidean
    (isSubmanifold := fun x hx => by
      rcases hx with h | h
      · obtain ⟨F₀, hF₀⟩ := F.exists_isLocalEquation x h
        exact ⟨F₀, hF₀.congr_inter isClosed_closure.isOpen_compl (hMN x h)
          (union_inter_compl_closure M N)⟩
      · obtain ⟨G₀, hG₀⟩ := G.exists_isLocalEquation x h
        exact ⟨G₀, hG₀.congr_inter isClosed_closure.isOpen_compl (hNM x h)
          (by rw [Set.union_comm]; exact union_inter_compl_closure N M)⟩)
    (toFun := fun x t =>
      if h : (x : E) ∈ M then F.toFun ⟨x, h⟩ t else G.toFun ⟨x, x.2.resolve_left h⟩ t)
    (continuous_toFun := by
      have hA : IsClopen {p : ↥(M ∪ N) × unitInterval | (p.1 : E) ∈ M} := by
        constructor
        · have : {p : ↥(M ∪ N) × unitInterval | (p.1 : E) ∈ M} =
              (fun p : ↥(M ∪ N) × unitInterval => (p.1 : E)) ⁻¹' (closure M) := by
            ext p
            constructor
            · exact fun h => subset_closure h
            · intro h
              by_contra hM
              exact hNM _ (p.1.2.resolve_left hM) h
          rw [this]
          exact isClosed_closure.preimage (continuous_subtype_val.comp continuous_fst)
        · have : {p : ↥(M ∪ N) × unitInterval | (p.1 : E) ∈ M} =
              (fun p : ↥(M ∪ N) × unitInterval => (p.1 : E)) ⁻¹' (closure N)ᶜ := by
            ext p
            constructor
            · exact fun h => hMN _ h
            · intro h
              by_contra hM
              exact h (subset_closure (p.1.2.resolve_left hM))
          rw [this]
          exact isClosed_closure.isOpen_compl.preimage (continuous_subtype_val.comp continuous_fst)
      refine continuous_dite_of_isClopen hA
        (f := fun p => F.toFun ⟨p.1.1, p.2⟩ p.1.2)
        (g := fun p => G.toFun ⟨p.1.1, p.1.1.2.resolve_left p.2⟩ p.1.2) ?_ ?_
      · exact F.continuous_toFun.comp
          (((continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).subtype_mk
            fun p => p.2).prodMk (continuous_snd.comp continuous_subtype_val))
      · exact G.continuous_toFun.comp
          (((continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).subtype_mk
            fun p => p.1.1.2.resolve_left p.2).prodMk (continuous_snd.comp continuous_subtype_val)))
    (map_zero := fun x => by
      by_cases h : (x : E) ∈ M
      · rw [dif_pos h, tangentSpace_union_left (hMN _ h)]
        exact F.map_zero_eq ⟨x, h⟩
      · rw [dif_neg h, tangentSpace_union_right (hNM _ (x.2.resolve_left h))]
        exact G.map_zero_eq ⟨x, x.2.resolve_left h⟩)
    (map_one := fun x => by
      by_cases h : (x : E) ∈ M
      · rw [dif_pos h]
        exact F.map_one ⟨x, h⟩
      · rw [dif_neg h]
        exact G.map_one ⟨x, x.2.resolve_left h⟩)

end FramingUnion

end HigherTangle

namespace HigherBord

variable {r n d l m : ℕ} {k k' : Fin d → ℕ}

/-- Two simplices of the space of embedded bordisms with the same intervals and disjoint
manifolds have a union. -/
theorem PBordSimplex.exists_union (σ τ : PBordSimplex r n d k l) (hI : τ.I = σ.I)
    (hd : Disjoint σ.M τ.M) : ∃ ρ : PBordSimplex r n d k l, ρ.I = σ.I ∧ ρ.M = σ.M ∪ τ.M := by
  obtain ⟨ρ, h1, h2⟩ := PBordSimplex.exists_iUnion σ.I (fun b : Bool => if b then σ else τ)
    (fun b => by cases b <;> simp [hI]) (fun a b hab => by
      cases a <;> cases b <;> simp_all [Function.onFun, disjoint_comm])
  refine ⟨ρ, h1, ?_⟩
  rw [h2]
  ext x
  simp [Set.mem_iUnion, or_comm]

/-- The union of two simplices of the space of embedded bordisms with the same intervals and
disjoint manifolds: the union of the manifolds, with the common intervals. -/
def PBordSimplex.union (σ τ : PBordSimplex r n d k l) (hI : τ.I = σ.I) (hd : Disjoint σ.M τ.M) :
    PBordSimplex r n d k l where
  I := σ.I
  M := σ.M ∪ τ.M
  subset_box := by
    obtain ⟨ρ, h1, h2⟩ := σ.exists_union τ hI hd
    rw [← h1, ← h2]
    exact ρ.subset_box
  isBounded := by
    obtain ⟨ρ, h1, h2⟩ := σ.exists_union τ hI hd
    rw [← h2]
    exact ρ.isBounded
  isClosed := by
    obtain ⟨ρ, h1, h2⟩ := σ.exists_union τ hI hd
    rw [← h1, ← h2]
    exact ρ.isClosed
  proper := by
    obtain ⟨ρ, h1, h2⟩ := σ.exists_union τ hI hd
    rw [← h1, ← h2]
    exact ρ.proper
  submersion := by
    obtain ⟨ρ, h1, h2⟩ := σ.exists_union τ hI hd
    rw [← h2]
    exact ρ.submersion
  cut_submersive := by
    obtain ⟨ρ, h1, h2⟩ := σ.exists_union τ hI hd
    rw [← h1, ← h2]
    exact ρ.cut_submersive

/-- The translation by `-a` in the `ℝ^r` direction of the total space is continuous. -/
theorem Total.continuous_sub_left (a : Fin r → ℝ) :
    Continuous fun x : Total r d l => ((x.1 - a, x.2) : Total r d l) :=
  (continuous_fst.sub continuous_const).prodMk continuous_snd

/-- The image in the ambient space of a translate, in the `ℝ^r` direction, of a subset of the
total space is the translate of the image. -/
theorem Total.image_translate (a : Fin r → ℝ) (M : Set (Total r d l)) :
    Total.toAmbient '' {x : Total r d l | (x.1 - a, x.2) ∈ M} =
      (fun e : Ambient r d l => e + (-a, 0, 0)) ⁻¹' (Total.toAmbient '' M) := by
  ext e
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨(x.1 - a, x.2), hx, ?_⟩
    simp [Total.toAmbient, sub_eq_add_neg]
  · rintro ⟨y, hy, hye⟩
    refine ⟨(y.1 + a, y.2), ?_, ?_⟩
    · simpa using hy
    · have h1 : e = y.toAmbient - (-a, 0, 0) := by rw [hye]; simp
      rw [h1]
      simp [Total.toAmbient, sub_eq_add_neg]

/-- The translate of a family of bordisms by a vector `a` of `ℝ^r`. -/
def PBordSimplex.translate (a : Fin r → ℝ) (σ : PBordSimplex r n d k l) :
    PBordSimplex r n d k l where
  I := σ.I
  M := {x | (x.1 - a, x.2) ∈ σ.M}
  subset_box x hx := σ.subset_box (x.1 - a, x.2) hx
  isBounded := by
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 σ.isBounded
    refine isBounded_iff_forall_norm_le.2 ⟨C + ‖a‖, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have h1 : ‖x.1 - a‖ ≤ C := hC _ ⟨_, hx, rfl⟩
    have h2 : ‖x.1‖ ≤ ‖x.1 - a‖ + ‖a‖ := by
      simpa using norm_add_le (x.1 - a) a
    linarith
  isClosed x hx hbox :=
    σ.isClosed _ ((Total.continuous_sub_left a).closure_preimage_subset σ.M hx) hbox
  proper K hK hKc := by
    refine isCompact_inter_preimage_of_isBounded ?_ (fun x hx hbox =>
      σ.isClosed _ ((Total.continuous_sub_left a).closure_preimage_subset σ.M hx) hbox) hK hKc
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 σ.isBounded
    refine isBounded_iff_forall_norm_le.2 ⟨C + ‖a‖, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have h1 : ‖x.1 - a‖ ≤ C := hC _ ⟨_, hx, rfl⟩
    have h2 : ‖x.1‖ ≤ ‖x.1 - a‖ + ‖a‖ := by
      simpa using norm_add_le (x.1 - a) a
    linarith
  submersion x hx := by
    rw [Total.image_translate]
    refine IsSubmersiveOnAt.preimage_add_const _ ?_
    have h := σ.submersion _ hx
    have h2 : Total.toAmbient ((x.1 - a, x.2) : Total r d l) = x.toAmbient + (-a, 0, 0) := by
      simp [Total.toAmbient, sub_eq_add_neg]
    rwa [h2] at h
  cut_submersive i j x hx h1 h2 := by
    rw [Total.image_translate]
    refine IsSubmersiveOnAt.preimage_add_const _ ?_
    have h := σ.cut_submersive i j _ hx h1 h2
    have h2 : Total.toAmbient ((x.1 - a, x.2) : Total r d l) = x.toAmbient + (-a, 0, 0) := by
      simp [Total.toAmbient, sub_eq_add_neg]
    rwa [h2] at h

end HigherBord

namespace HigherTangle

open HigherBord

section Union

variable {r e n l m : ℕ} {k k' : Fin (e + n) → ℕ}

/-- The point of the total space with Euclidean component `v` and parameter `s`, as a function
of both. -/
theorem continuous_fibrePoint (r d l : ℕ) :
    Continuous fun q : EuclideanSpace ℝ (Fin r ⊕ Fin d) × ExtSimplex l =>
      ((fun i => q.1 (Sum.inl i), fun j => q.1 (Sum.inr j), q.2) : Total r d l) := by
  refine (continuous_pi fun i => ?_).prodMk ((continuous_pi fun j => ?_).prodMk continuous_snd)
  · have hc : Continuous fun v : EuclideanSpace ℝ (Fin r ⊕ Fin d) => v (Sum.inl i) := by
      fun_prop
    exact hc.comp continuous_fst
  · have hc : Continuous fun v : EuclideanSpace ℝ (Fin r ⊕ Fin d) => v (Sum.inr j) := by
      fun_prop
    exact hc.comp continuous_fst

/-- Two families of bordisms with the same intervals and disjoint manifolds: no point of the
first manifold lies in the closure of the second. -/
theorem notMem_closure_of_disjoint {d : ℕ} {k : Fin d → ℕ} (σ τ : PBordSimplex r n d k l)
    (hI : τ.I = σ.I) (hd : Disjoint σ.M τ.M) {x : Total r d l} (hx : x ∈ σ.M) :
    x ∉ closure τ.M := fun h =>
  Set.disjoint_left.1 hd hx (τ.isClosed x h (hI ▸ σ.subset_box x hx))

/-- Two families of bordisms with the same intervals and disjoint manifolds: no point of a fibre
of the first lies in the closure of the fibre of the second. -/
theorem notMem_closure_fibre_of_disjoint {d : ℕ} {k : Fin d → ℕ} (σ τ : PBordSimplex r n d k l)
    (hI : τ.I = σ.I) (hd : Disjoint σ.M τ.M) (s : ExtSimplex l)
    (v : EuclideanSpace ℝ (Fin r ⊕ Fin d)) (hv : v ∈ fibre σ.M s) :
    v ∉ closure (fibre τ.M s) := fun h =>
  notMem_closure_of_disjoint σ τ hI hd hv
    (((continuous_fibrePoint r d l).comp (Continuous.prodMk_left s)).closure_preimage_subset
      τ.M h)

open Classical in
/-- The union of two simplices of framed tangles with the same intervals and disjoint manifolds:
the union of the manifolds, with the common intervals, framed on each of the two parts as that
part was. -/
noncomputable def TangSimplex.union (σ τ : TangSimplex r e n k l) (hI : τ.I = σ.I)
    (hd : Disjoint σ.M τ.M) : TangSimplex r e n k l where
  toPBordSimplex := σ.toPBordSimplex.union τ.toPBordSimplex hI hd
  framing s := (σ.framing s).union (τ.framing s)
    (notMem_closure_fibre_of_disjoint σ.toPBordSimplex τ.toPBordSimplex hI hd s)
    (notMem_closure_fibre_of_disjoint τ.toPBordSimplex σ.toPBordSimplex hI.symm hd.symm s)
  continuous_framing := by
    have hj := (continuous_fibrePoint r (e + n) l).comp
      (continuous_subtype_val.comp (continuous_fst :
        Continuous fun p : {q : EuclideanSpace ℝ (Fin r ⊕ Fin (e + n)) × ExtSimplex l //
          q.1 ∈ fibre (σ.M ∪ τ.M) q.2} × unitInterval => p.1))
    have hA : IsClopen {p : {q : EuclideanSpace ℝ (Fin r ⊕ Fin (e + n)) × ExtSimplex l //
        q.1 ∈ fibre (σ.M ∪ τ.M) q.2} × unitInterval | p.1.1.1 ∈ fibre σ.M p.1.1.2} := by
      constructor
      · have : {p : {q : EuclideanSpace ℝ (Fin r ⊕ Fin (e + n)) × ExtSimplex l //
            q.1 ∈ fibre (σ.M ∪ τ.M) q.2} × unitInterval | p.1.1.1 ∈ fibre σ.M p.1.1.2} =
            (fun p : {q : EuclideanSpace ℝ (Fin r ⊕ Fin (e + n)) × ExtSimplex l //
              q.1 ∈ fibre (σ.M ∪ τ.M) q.2} × unitInterval =>
              ((fun i => p.1.1.1 (Sum.inl i), fun j => p.1.1.1 (Sum.inr j), p.1.1.2) :
                Total r (e + n) l)) ⁻¹' closure σ.M := by
          ext p
          constructor
          · exact fun h => subset_closure h
          · intro h
            by_contra hM
            exact notMem_closure_of_disjoint τ.toPBordSimplex σ.toPBordSimplex hI.symm hd.symm
              (p.1.2.resolve_left hM) h
        rw [this]
        exact isClosed_closure.preimage hj
      · have : {p : {q : EuclideanSpace ℝ (Fin r ⊕ Fin (e + n)) × ExtSimplex l //
            q.1 ∈ fibre (σ.M ∪ τ.M) q.2} × unitInterval | p.1.1.1 ∈ fibre σ.M p.1.1.2} =
            (fun p : {q : EuclideanSpace ℝ (Fin r ⊕ Fin (e + n)) × ExtSimplex l //
              q.1 ∈ fibre (σ.M ∪ τ.M) q.2} × unitInterval =>
              ((fun i => p.1.1.1 (Sum.inl i), fun j => p.1.1.1 (Sum.inr j), p.1.1.2) :
                Total r (e + n) l)) ⁻¹' (closure τ.M)ᶜ := by
          ext p
          constructor
          · exact fun h => notMem_closure_of_disjoint σ.toPBordSimplex τ.toPBordSimplex hI hd h
          · intro h
            by_contra hM
            exact h (subset_closure (p.1.2.resolve_left hM))
        rw [this]
        exact isClosed_closure.isOpen_compl.preimage hj
    refine continuous_dite_of_isClopen hA
      (f := fun p => (σ.framing p.1.1.1.2).toFun ⟨p.1.1.1.1, p.2⟩ p.1.2)
      (g := fun p => (τ.framing p.1.1.1.2).toFun ⟨p.1.1.1.1, p.1.1.2.resolve_left p.2⟩ p.1.2)
      ?_ ?_
    · exact σ.continuous_framing.comp
        (((continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).subtype_mk
          fun p => p.2).prodMk (continuous_snd.comp continuous_subtype_val))
    · exact τ.continuous_framing.comp
        (((continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).subtype_mk
          fun p => p.1.1.2.resolve_left p.2).prodMk (continuous_snd.comp continuous_subtype_val))

namespace TangSimplex

/-- On the first part, the union is framed as the first simplex. -/
theorem union_toFun_left (σ τ : TangSimplex r e n k l) (hI : τ.I = σ.I) (hd : Disjoint σ.M τ.M)
    (s : ExtSimplex l) (v : EuclideanSpace ℝ (Fin r ⊕ Fin (e + n))) (hv : v ∈ fibre σ.M s)
    (hv' : v ∈ fibre (σ.union τ hI hd).M s) (t : unitInterval) :
    ((σ.union τ hI hd).framing s).toFun ⟨v, hv'⟩ t = (σ.framing s).toFun ⟨v, hv⟩ t :=
  dif_pos hv

/-- On the second part, the union is framed as the second simplex. -/
theorem union_toFun_right (σ τ : TangSimplex r e n k l) (hI : τ.I = σ.I) (hd : Disjoint σ.M τ.M)
    (s : ExtSimplex l) (v : EuclideanSpace ℝ (Fin r ⊕ Fin (e + n))) (hv : v ∈ fibre τ.M s)
    (hv' : v ∈ fibre (σ.union τ hI hd).M s) (t : unitInterval) :
    ((σ.union τ hI hd).framing s).toFun ⟨v, hv'⟩ t = (τ.framing s).toFun ⟨v, hv⟩ t :=
  dif_neg fun h => Set.disjoint_left.1 hd h hv

/-- Two simplices of framed tangles with the same intervals and disjoint manifolds have exactly
one union: a simplex with these intervals whose manifold is the union of the two manifolds and
whose framing restricts to the two given framings. -/
theorem existsUnique_union (σ τ : TangSimplex r e n k l) (hI : τ.I = σ.I)
    (hd : Disjoint σ.M τ.M) :
    ∃! ρ : TangSimplex r e n k l, ρ.I = σ.I ∧ ρ.M = σ.M ∪ τ.M ∧
      (∀ s v (hv : v ∈ fibre σ.M s) (hv' : v ∈ fibre ρ.M s) t,
        (ρ.framing s).toFun ⟨v, hv'⟩ t = (σ.framing s).toFun ⟨v, hv⟩ t) ∧
      ∀ s v (hv : v ∈ fibre τ.M s) (hv' : v ∈ fibre ρ.M s) t,
        (ρ.framing s).toFun ⟨v, hv'⟩ t = (τ.framing s).toFun ⟨v, hv⟩ t := by
  refine ⟨σ.union τ hI hd, ⟨rfl, rfl, fun s v hv hv' t => union_toFun_left σ τ hI hd s v hv hv' t,
    fun s v hv hv' t => union_toFun_right σ τ hI hd s v hv hv' t⟩, ?_⟩
  rintro ρ ⟨h1, h2, h3, h4⟩
  refine TangSimplex.ext_framing (PBordSimplex.ext h1 h2) fun s v hv hv' t => ?_
  rcases hv' with h | h
  · rw [h3 s v h hv t, union_toFun_left σ τ hI hd s v h (Or.inl h) t]
  · rw [h4 s v h hv t, union_toFun_right σ τ hI hd s v h (Or.inr h) t]

end TangSimplex

end Union

section FramingTranslate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- A local equation of `M` at `x + b` gives a local equation of the translate of `M` at `x`. -/
theorem isLocalEquation_preimage_add_const [NormedSpace ℝ E] {M : Set E} {x : E} (b : E) {c : ℕ}
    {F : E → Fin c → ℝ} (h : IsLocalEquation M (x + b) F) :
    IsLocalEquation ((fun y => y + b) ⁻¹' M) x fun y => F (y + b) := by
  obtain ⟨hF, hs, U, hU, hxU, hMU⟩ := h
  have hfd : fderiv ℝ (fun y => F (y + b)) x = fderiv ℝ F (x + b) := fderiv_comp_add_right b
  refine ⟨hF.comp (contDiff_id.add contDiff_const), ?_, (fun y => y + b) ⁻¹' U,
    hU.preimage (continuous_id.add continuous_const), hxU, ?_⟩
  · rw [hfd]
    exact hs
  · rw [← Set.preimage_inter, hMU]
    rfl

/-- The tangent space of a translate of a submanifold `M` at `x` is the tangent space of `M` at
the translated point. -/
theorem tangentSpace_preimage_add_const {M : Set E} {x : E} (b : E) {c : ℕ}
    {F : E → Fin c → ℝ} (h : IsLocalEquation M (x + b) F) (hx : x + b ∈ M) :
    tangentSpace ((fun y => y + b) ⁻¹' M) x = tangentSpace M (x + b) := by
  rw [tangentSpace_eq_ker (isLocalEquation_preimage_add_const b h) hx, tangentSpace_eq_ker h hx,
    show fderiv ℝ (fun y => F (y + b)) x = fderiv ℝ F (x + b) from fderiv_comp_add_right b]

/-- A translate of a framed subset, with the same base plane: the plane at a point is the plane
of the given framing at the translated point. -/
noncomputable def Framing.translate {c : ℕ} {M : Set E} {P₀ : Submodule ℝ E}
    (F : Framing (StableFraming.self _) c M P₀) (b : E) {M' : Set E}
    (hM : M' = (fun y => y + b) ⁻¹' M) : Framing (StableFraming.self _) c M' P₀ :=
  Framing.ofEuclidean
    (isSubmanifold := fun x hx => by
      subst hM
      obtain ⟨G, hG⟩ := F.exists_isLocalEquation _ hx
      exact ⟨_, isLocalEquation_preimage_add_const b hG⟩)
    (toFun := fun x t => F.toFun ⟨x + b, hM.subset x.2⟩ t)
    (continuous_toFun := by
      have h1 : Continuous fun p : ↥M' × unitInterval =>
          ((⟨(p.1 : E) + b, hM.subset p.1.2⟩ : M), p.2) :=
        (((continuous_subtype_val.comp continuous_fst).add continuous_const).subtype_mk _).prodMk
          continuous_snd
      exact F.continuous_toFun.comp h1)
    (map_zero := fun x => by
      obtain ⟨x, hx⟩ := x
      subst hM
      obtain ⟨G, hG⟩ := F.exists_isLocalEquation _ hx
      rw [tangentSpace_preimage_add_const b hG hx]
      exact F.map_zero_eq ⟨x + b, hx⟩)
    (map_one := fun x => F.map_one ⟨_, hM.subset x.2⟩)

end FramingTranslate

section Translate

variable {r e n l m : ℕ} {k k' : Fin (e + n) → ℕ}

/-- The vector `(a, 0)` of `ℝ^r × ℝ^d`. -/
noncomputable def inlVec (d : ℕ) (a : Fin r → ℝ) : EuclideanSpace ℝ (Fin r ⊕ Fin d) :=
  WithLp.toLp 2 (Sum.elim a 0)

/-- The fibres of a translate, in the `ℝ^r` direction, of a family are the translates of the
fibres. -/
theorem fibre_translate {d : ℕ} (a : Fin r → ℝ) (M : Set (Total r d l)) (s : ExtSimplex l) :
    fibre {x : Total r d l | (x.1 - a, x.2) ∈ M} s =
      (fun y => y + -inlVec d a) ⁻¹' fibre M s := by
  ext v
  have h : ((fun i => v (Sum.inl i)) - a, (fun j => v (Sum.inr j)), s) =
      (((fun i => (v + -inlVec d a) (Sum.inl i)), (fun j => (v + -inlVec d a) (Sum.inr j)), s) :
        Total r d l) := by
    refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun j => ?_) rfl)
    · simp [inlVec, sub_eq_add_neg]
    · simp [inlVec]
  change (_ : Total r d l) ∈ M ↔ (_ : Total r d l) ∈ M
  rw [h]

/-- The translate of a simplex of framed tangles by a vector `a` of `ℝ^r`: the manifold is
translated, and the plane at a point is the plane of the given framing at the point that is
translated to it. -/
noncomputable def TangSimplex.translate (a : Fin r → ℝ) (σ : TangSimplex r e n k l) :
    TangSimplex r e n k l where
  toPBordSimplex := σ.toPBordSimplex.translate a
  framing s := (σ.framing s).translate (-inlVec (e + n) a) (fibre_translate a σ.M s)
  continuous_framing := by
    have h1 : Continuous fun p : {q : EuclideanSpace ℝ (Fin r ⊕ Fin (e + n)) × ExtSimplex l //
        q.1 ∈ fibre (σ.toPBordSimplex.translate a).M q.2} × unitInterval =>
        ((⟨(p.1.1.1 + -inlVec (e + n) a, p.1.1.2), (fibre_translate a σ.M p.1.1.2).subset p.1.2⟩ :
          {q : EuclideanSpace ℝ (Fin r ⊕ Fin (e + n)) × ExtSimplex l // q.1 ∈ fibre σ.M q.2}),
          p.2) :=
      ((((continuous_fst.comp (continuous_subtype_val.comp continuous_fst)).add
        continuous_const).prodMk
          (continuous_snd.comp (continuous_subtype_val.comp continuous_fst))).subtype_mk _).prodMk
            continuous_snd
    exact σ.continuous_framing.comp h1

namespace TangSimplex

/-- Translations commute with the spatial structure maps. -/
theorem translate_spatial (a : Fin r → ℝ) (f : Fin (m + 1) → Fin (l + 1))
    (σ : TangSimplex r e n k l) : (σ.spatial f).translate a = (σ.translate a).spatial f :=
  TangSimplex.ext_framing (PBordSimplex.ext rfl rfl) fun _ _ _ _ _ => rfl

/-- Translations commute with the simplicial structure maps. -/
theorem translate_reindex (a : Fin r → ℝ)
    (g : ∀ i : Fin (e + n), Fin (k' i + 1) →o Fin (k i + 1)) (σ : TangSimplex r e n k l) :
    (σ.reindex g).translate a = (σ.translate a).reindex g :=
  TangSimplex.ext_framing (PBordSimplex.ext rfl rfl) fun _ _ _ _ _ => rfl

/-- The translation by zero is the identity. -/
theorem translate_zero (σ : TangSimplex r e n k l) : σ.translate 0 = σ := by
  refine TangSimplex.ext_framing (PBordSimplex.ext rfl ?_) fun s v hv hv' t => ?_
  · ext x
    change (x.1 - 0, x.2) ∈ σ.M ↔ x ∈ σ.M
    rw [sub_zero]
  · have h0 : v + -inlVec (e + n) (0 : Fin r → ℝ) = v := by
      ext i
      rcases i with i | j <;> simp [inlVec]
    exact σ.framing_congr_point s h0 _ hv' t

/-- Translating by `a` and then by `b` is translating by `a + b`. -/
theorem translate_translate (a b : Fin r → ℝ) (σ : TangSimplex r e n k l) :
    (σ.translate a).translate b = σ.translate (a + b) := by
  refine TangSimplex.ext_framing (PBordSimplex.ext rfl ?_) fun s v hv hv' t => ?_
  · ext x
    change (x.1 - b - a, x.2) ∈ σ.M ↔ (x.1 - (a + b), x.2) ∈ σ.M
    rw [sub_sub, add_comm b a]
  · have h0 : v + -inlVec (e + n) b + -inlVec (e + n) a = v + -inlVec (e + n) (a + b) := by
      ext i
      rcases i with i | j
      · simp [inlVec]
        ring
      · simp [inlVec]
    exact σ.framing_congr_point s h0 _ _ t

/-- Two simplices of framed tangles in `ℝ^r × ℝ^e × ℝ^n` with `r ≥ 1` can be moved apart: some
translate of the second is disjoint from the first. -/
theorem exists_disjoint_translate (hr : 0 < r) (σ τ : TangSimplex r e n k l) :
    ∃ a : Fin r → ℝ, Disjoint σ.M (τ.translate a).M := by
  obtain ⟨C₁, hC₁⟩ := isBounded_iff_forall_norm_le.1 σ.isBounded
  obtain ⟨C₂, hC₂⟩ := isBounded_iff_forall_norm_le.1 τ.isBounded
  refine ⟨fun _ => |C₁| + |C₂| + 1, Set.disjoint_left.2 fun x hx hx' => ?_⟩
  have h1 : ‖x.1‖ ≤ C₁ := hC₁ _ ⟨x, hx, rfl⟩
  have h2 : ‖x.1 - fun _ => |C₁| + |C₂| + 1‖ ≤ C₂ := hC₂ _ ⟨_, hx', rfl⟩
  have h3 := norm_le_pi_norm x.1 ⟨0, hr⟩
  have h4 := norm_le_pi_norm (x.1 - fun _ => |C₁| + |C₂| + 1) ⟨0, hr⟩
  rw [Real.norm_eq_abs] at h3 h4
  simp only [Pi.sub_apply] at h4
  have h5 := abs_le.1 (h3.trans h1)
  have h6 := abs_le.1 (h4.trans h2)
  have h7 := le_abs_self C₁
  have h8 := le_abs_self C₂
  linarith [h5.2, h6.1]

end TangSimplex

end Translate

end HigherTangle
