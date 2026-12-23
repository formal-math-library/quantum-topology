/-
The parts of framed oriented links over the pieces of a manifold.
-/
import Canon.Lemmas.Skein.BandAnnulus
import Canon.Lemmas.Skein.BandFamilyOpens
import Canon.Lemmas.Skein.DisjointSum
import Canon.Skein.FramedSkeinModule

/-!
# The parts of framed oriented links over the pieces of a manifold

Let open sets `V i` partition a manifold.  An isotopy class of framed oriented links of the manifold
is the same as one of each piece.

## Main definitions and results

* `Skein.IsPart V b c`: the bands `c` are those bands of `b` which lie in `V`.
* `Skein.OrientedLinkClass.part`: the part of a class over a piece.
* `Skein.exists_forall_isPart`: links in the pieces are the parts of a link.
* `Skein.OrientedLinkClass.partEquiv`: a class is determined by its parts, which are arbitrary.
-/

open Set Function TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {V : Opens M} {n n' k k' : ℕ} {b : Fin n → ℝ × ℝ → M} {b' : Fin n' → ℝ × ℝ → M}
  {c : Fin k → ℝ × ℝ → V} {c' : Fin k' → ℝ × ℝ → V}

/-- The bands `c` of the open set `V` are those bands of the family `b` which meet `V`. -/
def IsPart (V : Opens M) (b : Fin n → ℝ × ℝ → M) (c : Fin k → ℝ × ℝ → V) : Prop :=
  ∃ e : Fin k → Fin n, Injective e ∧ (∀ a p, (c a p : M) = b (e a) p) ∧
    ∀ i p, b i p ∈ V → i ∈ range e

/-- The part of a family of bands is one. -/
theorem IsPart.isBandFamily (h : IsPart V b c) (hb : IsBandFamily I b) : IsBandFamily I c := by
  obtain ⟨e, he, hc, -⟩ := h
  refine IsBandFamily.of_subtype_val ?_
  simp only [hc]
  exact hb.reindex he

/-- A family of bands has a part over each piece. -/
theorem IsBandFamily.exists_isPart (hb : IsBandFamily I b) (hV : IsClosed (V : Set M)) :
    ∃ (k : ℕ) (c : Fin k → ℝ × ℝ → V), IsPart V b c := by
  obtain ⟨k, e, he, h1, h2⟩ :=
    exists_enumeration_of_isClopen (fun i => (hb.1 i).continuous) ⟨hV, V.isOpen⟩
  exact ⟨k, fun a p => ⟨b (e a) p, h1 a p⟩, e, he, fun _ _ => rfl, h2⟩

/-- Isotopic links have isotopic parts. -/
theorem OrientedFramedLink.BandIsotopic.isPart {L L' : OrientedFramedLink I M}
    (h : L.BandIsotopic L') (hV : IsClosed (V : Set M)) (hc : IsPart V L.2.1 c)
    (hc' : IsPart V L'.2.1 c') :
    BandIsotopic (⟨k, c, hc.isBandFamily L.2.2⟩ : OrientedFramedLink I V)
      ⟨k', c', hc'.isBandFamily L'.2.2⟩ := by
  obtain ⟨F, σ, s, hF, hfam, hs, h0, h1⟩ := h
  obtain ⟨e, he, hce, hmem⟩ := id hc
  obtain ⟨e', he', hce', hmem'⟩ := id hc'
  have hall : ∀ i u p u' p', F u i p ∈ V → F u' i p' ∈ V := fun i u p u' p' hp =>
    forall_mem_of_isClopen (f := fun q : ℝ × ℝ × ℝ => F q.1 i q.2) (hF i).continuous
      ⟨hV, V.isOpen⟩ (x₀ := (u, p)) hp (u', p')
  have hin : ∀ u a p, F u (e a) p ∈ V := fun u a p => hall _ 0 p _ _ (by
    rw [h0, ← hce]
    exact (c a p).2)
  have hto : ∀ a, ∃ a', e' a' = σ (e a) := fun a => hmem' _ (0, s (e a) * 0) (by
    rw [← h1]
    exact hin _ _ _)
  choose τ hτ using hto
  have hbij : Bijective τ := by
    refine ⟨fun a a' h => he (σ.injective ?_), fun a' => ?_⟩
    · rw [← hτ, ← hτ, h]
    · obtain ⟨a, ha⟩ := hmem (σ.symm (e' a')) (0, 0) (by
        rw [← h0]
        refine hall _ 1 (0, s (σ.symm (e' a')) * 0) _ _ ?_
        rw [h1, σ.apply_symm_apply, ← hce']
        exact (c' a' _).2)
      exact ⟨a, he' (by rw [hτ, ha, σ.apply_symm_apply])⟩
  refine ⟨fun u a p => ⟨F u (e a) p, hin u a p⟩, Equiv.ofBijective τ hbij, s ∘ e,
    fun a => (ContMDiff.subtypeVal_comp_iff V _).1 (hF (e a)),
    fun u hu => IsBandFamily.of_subtype_val (U := V) ((hfam u hu).reindex he), fun a => hs (e a),
    funext fun a => funext fun p => Subtype.ext ?_, fun a x t => Subtype.ext ?_⟩
  · exact (congrFun (congrFun h0 _) p).trans (hce a p).symm
  · exact (h1 (e a) x t).trans (by rw [← hτ]; exact (hce' _ _).symm)

/-- A link is isotopic to itself. -/
theorem OrientedFramedLink.BandIsotopic.rfl' (L : OrientedFramedLink I M) : L.BandIsotopic L :=
  ⟨fun _ => L.2.1, Equiv.refl _, fun _ => 1, fun i => (L.2.2.1 i).comp contDiff_snd.contMDiff,
    fun _ _ => L.2.2, fun _ => abs_one, rfl, fun i s t => by simp⟩

namespace OrientedLinkClass

/-- The part of an isotopy class of framed oriented links over a piece of the manifold. -/
def part (V : Opens M) (hV : IsClosed (V : Set M)) :
    OrientedLinkClass I M → OrientedLinkClass I V :=
  Quotient.lift
    (fun L => mk _ ((L.2.2.exists_isPart hV).choose_spec.choose_spec.isBandFamily L.2.2))
    fun L L' h => by
      induction h with
      | rel L L' h =>
        exact Quotient.sound (.rel _ _ (h.isPart hV (L.2.2.exists_isPart hV).choose_spec.choose_spec
          (L'.2.2.exists_isPart hV).choose_spec.choose_spec))
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- The part of the class of a family of bands. -/
theorem part_mk (hb : IsBandFamily I b) (hV : IsClosed (V : Set M)) (hc : IsPart V b c) :
    part V hV (mk b hb) = mk c (hc.isBandFamily hb) :=
  Quotient.sound (.rel _ _ ((OrientedFramedLink.BandIsotopic.rfl' ⟨n, b, hb⟩).isPart hV
    (hb.exists_isPart hV).choose_spec.choose_spec hc))

end OrientedLinkClass

section Partition

variable {ι : Type*} {V : ι → Opens M}

/-- The pieces of a partition into open sets are closed. -/
theorem isClosed_of_existsUnique_mem (hV : ∀ x, ∃! i, x ∈ V i) (i : ι) :
    IsClosed (V i : Set M) := by
  have h : (V i : Set M)ᶜ = ⋃ j : {j // j ≠ i}, (V j : Set M) := by
    ext x
    simp only [mem_compl_iff, SetLike.mem_coe, mem_iUnion, Subtype.exists, exists_prop]
    obtain ⟨j, hj, hj'⟩ := hV x
    exact ⟨fun hx => ⟨j, fun h => hx (h ▸ hj), hj⟩, fun ⟨l, hl, hx⟩ hi =>
      hl ((hj' l hx).trans (hj' i hi).symm)⟩
  exact ⟨h ▸ isOpen_iUnion fun j => (V j).isOpen⟩

/-- Families of bands in the pieces form one family. -/
theorem isBandFamily_of_pieces (hV : ∀ x, ∃! i, x ∈ V i) {k : ι → ℕ}
    {c : ∀ i, Fin (k i) → ℝ × ℝ → V i} (hc : ∀ i, IsBandFamily I (c i))
    {f : Fin n → Σ i, Fin (k i)} (hf : Injective f) :
    IsBandFamily I fun j p => (c (f j).1 (f j).2 p : M) := by
  refine ⟨fun j => (hc _).subtype_val.1 _, fun j => (hc _).subtype_val.2.1 _,
    fun j => (hc _).subtype_val.2.2.1 _, fun j j' s t s' t' ht ht' h => ?_,
    fun j => (hc _).subtype_val.2.2.2.2 _⟩
  have h1 : ∀ x y : Σ i, Fin (k i), (c x.1 x.2 (s, t) : M) = c y.1 y.2 (s', t') →
      x = y ∧ t = t' ∧ ∃ m : ℤ, s' = s + m := by
    rintro ⟨i, a⟩ ⟨i', a'⟩ h
    obtain rfl : i = i' := (hV _).unique (c i a (s, t)).2 (h ▸ (c i' a' (s', t')).2)
    obtain ⟨rfl, h2⟩ := (hc i).2.2.2.1 a a' s t s' t' ht ht' (Subtype.ext h)
    exact ⟨rfl, h2⟩
  exact ⟨hf (h1 _ _ h).1, (h1 _ _ h).2⟩

/-- The bands of a family are those of its parts. -/
theorem exists_equiv_of_isPart (hV : ∀ x, ∃! i, x ∈ V i) {k : ι → ℕ}
    {c : ∀ i, Fin (k i) → ℝ × ℝ → V i} (h : ∀ i, IsPart (V i) b (c i)) :
    ∃ e : Fin n ≃ Σ i, Fin (k i), ∀ j p, b j p = c (e j).1 (e j).2 p := by
  choose e he hce hmem using h
  have hbij : Bijective fun x : Σ i, Fin (k i) => e x.1 x.2 := by
    refine ⟨?_, fun j => ?_⟩
    · rintro ⟨i, a⟩ ⟨i', a'⟩ h
      have h1 : (c i a 0 : M) = c i' a' 0 := by
        rw [hce, hce]
        exact congrFun (congrArg b h) 0
      obtain rfl : i = i' := (hV _).unique (c i a 0).2 (h1 ▸ (c i' a' 0).2)
      exact congrArg _ (he i h)
    · obtain ⟨i, hi, -⟩ := hV (b j 0)
      obtain ⟨a, ha⟩ := hmem i j 0 hi
      exact ⟨⟨i, a⟩, ha⟩
  refine ⟨(Equiv.ofBijective _ hbij).symm, fun j p => ?_⟩
  rw [hce]
  exact congrFun (congrArg b ((Equiv.ofBijective _ hbij).apply_symm_apply j).symm) p

variable [Finite ι]

/-- **Links in the pieces are the parts of a link.** -/
theorem exists_forall_isPart (hV : ∀ x, ∃! i, x ∈ V i) {k : ι → ℕ}
    {c : ∀ i, Fin (k i) → ℝ × ℝ → V i} (hc : ∀ i, IsBandFamily I (c i)) :
    ∃ (n : ℕ) (b : Fin n → ℝ × ℝ → M), IsBandFamily I b ∧ ∀ i, IsPart (V i) b (c i) := by
  cases nonempty_fintype ι
  let e := Fintype.equivFin (Σ i, Fin (k i))
  have he : ∀ x p, (c (e.symm (e x)).1 (e.symm (e x)).2 p : M) = c x.1 x.2 p := fun x p => by
    rw [e.symm_apply_apply]
  refine ⟨_, _, isBandFamily_of_pieces hV hc e.symm.injective, fun i =>
    ⟨fun a => e ⟨i, a⟩, fun a a' h => by simpa using h, fun a p => (he ⟨i, a⟩ p).symm,
      fun j p hj => ?_⟩⟩
  obtain ⟨⟨i', a⟩, rfl⟩ := e.surjective j
  have hj' : (c i' a p : M) ∈ V i := by
    rw [← he ⟨i', a⟩ p]
    exact hj
  obtain rfl : i = i' := (hV _).unique hj' (c i' a p).2
  exact ⟨a, rfl⟩

/-- Chains of steps in each of finitely many places form one chain. -/
theorem eqvGen_pi {X : ι → Type*} {r : ∀ i, X i → X i → Prop} (hr : ∀ i x, r i x x)
    {x y : ∀ i, X i} (h : ∀ i, Relation.EqvGen (r i) (x i) (y i)) :
    Relation.EqvGen (fun x y => ∀ i, r i (x i) (y i)) x y := by
  classical
  cases nonempty_fintype ι
  have step : ∀ (z : ∀ i, X i) (i : ι) {u v : X i}, Relation.EqvGen (r i) u v →
      Relation.EqvGen (fun x y => ∀ i, r i (x i) (y i)) (update z i u) (update z i v) := by
    intro z i u v huv
    induction huv with
    | rel u v huv =>
      refine .rel _ _ fun j => ?_
      rcases eq_or_ne j i with rfl | hj
      · simpa using huv
      · simpa [hj] using hr j _
    | refl => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih ih' => exact .trans _ _ _ ih ih'
  suffices hs : ∀ s : Finset ι,
      Relation.EqvGen (fun x y => ∀ i, r i (x i) (y i)) x (s.piecewise y x) by
    simpa using hs Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using .refl x
  | insert a s ha ih =>
    refine .trans _ _ _ ih ?_
    have h1 := step (s.piecewise y x) a (h a)
    rwa [← Finset.piecewise_insert, update_eq_self_iff.2 (by simp [ha])] at h1

omit [Finite ι] in
/-- Links whose parts are joined by isotopies of bands are isotopic. -/
theorem OrientedLinkClass.mk_eq_of_bandIsotopic (hV : ∀ x, ∃! i, x ∈ V i)
    {x y : ∀ i, OrientedFramedLink I (V i)} (h : ∀ i, (x i).BandIsotopic (y i))
    (hb : IsBandFamily I b) (hb' : IsBandFamily I b') (hx : ∀ i, IsPart (V i) b (x i).2.1)
    (hy : ∀ i, IsPart (V i) b' (y i).2.1) : mk b hb = mk b' hb' := by
  obtain ⟨e, he⟩ := exists_equiv_of_isPart hV hx
  obtain ⟨e', he'⟩ := exists_equiv_of_isPart hV hy
  have he'' : ∀ x q, b' (e'.symm x) q = (y x.1).2.1 x.2 q := fun x q => by
    rw [he', e'.apply_symm_apply]
  choose F σ s hF hfam hs h0 h1 using h
  refine Quotient.sound (.rel _ _ ⟨fun u j p => (F (e j).1 u (e j).2 p : M),
    (e.trans (Equiv.sigmaCongrRight σ)).trans e'.symm, fun j => s (e j).1 (e j).2,
    fun j => contMDiff_subtype_val.comp (hF _ _), fun u hu =>
      isBandFamily_of_pieces hV (fun i => hfam i u hu) e.injective, fun j => hs _ _,
    funext fun j => funext fun p => ?_, fun j u t => ?_⟩)
  · exact (congrArg (fun f => (f (e j).2 p : M)) (h0 (e j).1)).trans (he j p).symm
  · exact (congrArg Subtype.val (h1 (e j).1 (e j).2 u t)).trans
      (he'' ⟨(e j).1, σ (e j).1 (e j).2⟩ _).symm

/-- **A framed oriented link is determined by its parts**, up to isotopy. -/
theorem OrientedLinkClass.ext_part (hV : ∀ x, ∃! i, x ∈ V i) {x y : OrientedLinkClass I M}
    (h : ∀ i, part (V i) (isClosed_of_existsUnique_mem hV i) x =
      part (V i) (isClosed_of_existsUnique_mem hV i) y) : x = y := by
  obtain ⟨L, rfl⟩ := Quotient.mk_surjective x
  obtain ⟨L', rfl⟩ := Quotient.mk_surjective y
  have hp : ∀ (L : OrientedFramedLink I M) i, ∃ x : OrientedFramedLink I (V i),
      IsPart (V i) L.2.1 x.2.1 := fun L i =>
    let ⟨k, c, hc⟩ := L.2.2.exists_isPart (isClosed_of_existsUnique_mem hV i)
    ⟨⟨k, c, hc.isBandFamily L.2.2⟩, hc⟩
  choose x hx using hp L
  choose y hy using hp L'
  let u : (∀ i, OrientedFramedLink I (V i)) → OrientedLinkClass I M := fun z =>
    mk _ (exists_forall_isPart hV fun i => (z i).2.2).choose_spec.choose_spec.1
  have hu : ∀ z : ∀ i, OrientedFramedLink I (V i), ∀ L : OrientedFramedLink I M,
      (∀ i, IsPart (V i) L.2.1 (z i).2.1) → Quotient.mk _ L = u z := fun z L hz =>
    mk_eq_of_bandIsotopic hV (fun i => .rfl' _) L.2.2 _ hz
      (exists_forall_isPart hV fun i => (z i).2.2).choose_spec.choose_spec.2
  have h2 := eqvGen_pi (x := x) (y := y) (fun i => OrientedFramedLink.BandIsotopic.rfl') fun i =>
    Quotient.exact ((part_mk L.2.2 _ (hx i)).symm.trans ((h i).trans (part_mk L'.2.2 _ (hy i))))
  refine (hu x L hx).trans (Eq.trans ?_ (hu y L' hy).symm)
  clear hx hy
  induction h2 with
  | rel z z' h =>
    exact mk_eq_of_bandIsotopic hV h _ _
      (exists_forall_isPart hV fun i => (z i).2.2).choose_spec.choose_spec.2
      (exists_forall_isPart hV fun i => (z' i).2.2).choose_spec.choose_spec.2
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- **A framed oriented link is one in each piece**, up to isotopy. -/
def OrientedLinkClass.partEquiv (I : ModelWithCorners ℝ E H) (hV : ∀ x, ∃! i, x ∈ V i) :
    OrientedLinkClass I M ≃ ∀ i, OrientedLinkClass I (V i) :=
  Equiv.ofBijective (fun x i => part (V i) (isClosed_of_existsUnique_mem hV i) x)
    ⟨fun _ _ h => ext_part hV (congrFun h), fun y =>
      let ⟨_, _, hb, h⟩ := exists_forall_isPart hV fun i => (y i).out.2.2
      ⟨mk _ hb, funext fun i => (part_mk hb _ (h i)).trans (Quotient.out_eq _)⟩⟩

/-- The link with given parts. -/
theorem OrientedLinkClass.partEquiv_mk (hV : ∀ x, ∃! i, x ∈ V i) (hb : IsBandFamily I b)
    {k : ι → ℕ} {c : ∀ i, Fin (k i) → ℝ × ℝ → V i} (h : ∀ i, IsPart (V i) b (c i)) :
    partEquiv I hV (mk b hb) = fun i => mk (c i) ((h i).isBandFamily hb) :=
  funext fun i => part_mk hb (isClosed_of_existsUnique_mem hV i) (h i)

end Partition

end Skein
