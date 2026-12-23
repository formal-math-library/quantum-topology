/-
Manifolds glued to themselves, with a cylinder in between.
-/
import Canon.Lemmas.StatementNotions.PLProducts.FibreTransport
import Canon.Lemmas.StatementNotions.PLUnion.Boundary
import Canon.Lemmas.StatementNotions.PLUnion.ProductFields

/-!
# Gluing a manifold to itself

Let a manifold `X` be glued to itself along two copies of `Y` in its boundary.  With a cylinder on
`Y` in between, the result is the union of `X` and the cylinder.

## Main results

* `PLBlob.exists_gluedAlong`: manifolds that meet in a part of their boundaries are glued along it.
* `PLTopology.exists_isPL_separating`: disjoint closed sets are separated by a piecewise-linear
  function.
* `PLBlob.Gluing.exists_gluedAlong`: a manifold glued to itself.
-/

open Set PLBlob PLTopology

namespace PLTopology

/-- Disjoint closed sets in a manifold are separated by a piecewise-linear function. -/
theorem exists_isPL_separating {k : ℕ} {X : Manifold k} {A B : Set X} (hA : IsClosed A)
    (hB : IsClosed B) (h : Disjoint A B) : ∃ φ : X → OneBall.unit.carrier, IsPL φ ∧
      (∀ x ∈ A, (φ x).1 = 0) ∧ ∀ x ∈ B, (φ x).1 = 1 := by
  have : CompactSpace X := isCompact_iff_compactSpace.1 X.isCompact
  have key : ∃ f : (Fin X.ambientDim → ℝ) → ℝ, IsPLOn f X.carrier ∧ (∀ x : X, 0 ≤ f x) ∧
      (∀ x ∈ A, f x.1 = 0) ∧ ∀ x ∈ B, 0 < f x.1 := by
    refine hB.isCompact.induction_on (p := fun S => ∃ f : (Fin X.ambientDim → ℝ) → ℝ,
      IsPLOn f X.carrier ∧ (∀ x : X, 0 ≤ f x) ∧ (∀ x ∈ A, f x.1 = 0) ∧ ∀ x ∈ S, 0 < f x.1)
      ⟨0, isPLOn_const 0 _, fun _ => le_rfl, fun _ _ => rfl, fun _ h => h.elim⟩
      (fun S T hST ⟨f, hf, h0, hfA, hfT⟩ => ⟨f, hf, h0, hfA, fun x hx => hfT x (hST hx)⟩)
      (fun S T ⟨f, hf, h0, hfA, hfS⟩ ⟨g, hg, h0', hgA, hgT⟩ => ⟨f + g, hf.add hg,
        fun x => add_nonneg (h0 x) (h0' x), fun x hx => ?_, ?_⟩) fun x hx => ?_
    · rw [Pi.add_apply, hfA x hx, hgA x hx, add_zero]
    · rintro x (hx | hx)
      exacts [add_pos_of_pos_of_nonneg (hfS x hx) (h0' x),
        add_pos_of_nonneg_of_pos (h0 x) (hgT x hx)]
    · obtain ⟨T, hT, hTx, h1⟩ := PLProducts.exists_bump x
        (hA.isOpen_compl.mem_nhds (disjoint_right.1 h hx)) one_pos
      have hf (z : X) : Function.extend Subtype.val T 0 z.1 = T z :=
        Subtype.val_injective.extend_apply T 0 z
      have hT' : IsPL fun z : X => (⟨T z, trivial⟩ : (univ : Set ℝ)) := hT
      have hc : Continuous T := continuous_subtype_val.comp hT'.continuous
      refine ⟨{z | 0 < T z}, mem_nhdsWithin_of_mem_nhds
        ((isOpen_lt continuous_const hc).mem_nhds hTx), Function.extend Subtype.val T 0,
        isPLOn_of_isCompact X.isCompact ((isPL_iff_isPLOn hf).1 hT'), fun z => ?_, fun z hz => ?_,
        fun z hz => ?_⟩
      · exact (hf z).symm ▸ (h1 z).1
      · rw [hf]
        by_contra h'
        exact (h1 z).2.2 h' hz
      · exact (hf z).symm ▸ hz
  obtain ⟨f, hf, h0, hfA, hfB⟩ := key
  obtain ⟨δ, hδ, hδB⟩ := hB.isCompact.exists_forall_le' (f := fun x : X => f x.1)
    (continuousOn_iff_continuous_domRestrict.1 hf.1).continuousOn hfB
  let g (z : Fin X.ambientDim → ℝ) : ℝ := 1 - max 0 (1 - δ⁻¹ * f z)
  have hδf : IsPLOn (fun z => δ⁻¹ * f z) X.carrier :=
    ((isPLOn_affine (δ⁻¹ • LinearMap.id : ℝ →ₗ[ℝ] ℝ).toAffineMap univ).comp hf
      (mapsTo_univ _ _)).congr fun z _ => by simp
  have hg : IsPLOn g X.carrier := (isPLOn_const 1 _).sub ((isPLOn_const 0 _).max
    ((isPLOn_const 1 _).sub (hδf)))
  refine ⟨fun x => ⟨g x, ?_, ?_⟩, (isPL_iff_isPLOn (f' := g) fun _ => rfl).2 fun _ _ =>
    ⟨_, self_mem_nhdsWithin, hg⟩, fun x hx => ?_, fun x hx => ?_⟩
  · exact sub_nonneg.2 (max_le zero_le_one (sub_le_self _ (mul_nonneg (inv_nonneg.2 hδ.le) (h0 x))))
  · exact sub_le_self _ (le_max_left _ _)
  · simp [g, hfA x hx]
  · have : 1 ≤ δ⁻¹ * f x := by
      rw [inv_mul_eq_div, one_le_div hδ]
      exact hδB x hx
    simp [g, this]

end PLTopology

namespace PLBlob

variable {k : ℕ} {M M' : Manifold (k + 1)} {Y : Manifold k}

/-- Two manifolds that are embedded in one space, where they meet in a part of the boundary of both,
are **glued** along this part. -/
theorem exists_gluedAlong (p : BoundaryPart M Y) (p' : BoundaryPart M' Y) {N : ℕ}
    {u : M → (univ : Set (Fin N → ℝ))} {u' : M' → (univ : Set (Fin N → ℝ))} (hu : IsPL u)
    (hu' : IsPL u') (hui : Function.Injective u) (hui' : Function.Injective u')
    (h : ∀ x x', u x = u' x' ↔ ∃ y, x = M.incl (p.incl y) ∧ x' = M'.incl (p'.incl y)) :
    ∃ (W : Manifold (k + 1)) (G : GluedAlong M M' Y W) (e : W → (univ : Set (Fin N → ℝ))),
      IsPL e ∧ Function.Injective e ∧ G.left = p ∧ G.right = p' ∧ e ∘ G.inl = u ∧
        e ∘ G.inr = u' := by
  have hc {X : Manifold (k + 1)} {i : X → (univ : Set (Fin N → ℝ))} (hi : IsPL i) :
      IsCompact (Subtype.val '' range i) :=
    (isCompact_range hi.continuous).image continuous_subtype_val
  have hY : Subtype.val '' range u ∩ Subtype.val '' range u' =
      Subtype.val '' range (u ∘ M.incl ∘ p.incl) := by
    ext z
    constructor
    · rintro ⟨⟨-, ⟨x, rfl⟩, rfl⟩, -, ⟨x', rfl⟩, hx⟩
      obtain ⟨y, rfl, -⟩ := (h x x').1 (Subtype.ext hx.symm)
      exact ⟨_, ⟨y, rfl⟩, rfl⟩
    · rintro ⟨-, ⟨y, rfl⟩, rfl⟩
      exact ⟨⟨_, mem_range_self _, rfl⟩, _, ⟨_, ((h _ _).2 ⟨y, rfl, rfl⟩).symm⟩, rfl⟩
  have hY' : Subtype.val '' range u ∩ Subtype.val '' range u' =
      Subtype.val '' range (u' ∘ M'.incl ∘ p'.incl) := by
    rw [hY]
    exact congrArg _ (congrArg range (funext fun y => (h _ _).2 ⟨y, rfl, rfl⟩))
  have hsub {X : Manifold (k + 1)} (q : BoundaryPart X Y) {i : X → (univ : Set (Fin N → ℝ))}
      (hi : IsPL i) (hii : Function.Injective i) : Subtype.val '' range (i ∘ X.incl ∘ q.incl) ⊆
        boundarySet (k + 1) (Subtype.val '' range i) := by
    rintro - ⟨-, ⟨y, rfl⟩, rfl⟩
    exact (mem_rimSet_image (k := k + 1) hi hii).2 (q.incl y).2
  have key {x} (hx : x ∈ Subtype.val '' range u ∪ Subtype.val '' range u') :=
    PLTopology.isLocallyCube_union_rest (k := k) (fun _ => isLocallyCube_image hu hui) (hc hu)
      (fun _ => isLocallyCube_image hu' hui') (hc hu')
      (hY ▸ fun _ => isLocallyCube_image (hu.comp (M.isPL_incl.comp p.isPL_incl))
        (hui.comp (M.incl_injective.comp p.incl_injective))) (hY ▸ hsub p hu hui)
      (hY' ▸ hsub p' hu' hui')
      (fun _ => isLocallyCube_image (hu.comp (M.isPL_incl.comp p.isPL_restIncl))
        (hui.comp (M.incl_injective.comp p.restIncl_injective)))
      (fun _ => isLocallyCube_image (hu'.comp (M'.isPL_incl.comp p'.isPL_restIncl))
        (hui'.comp (M'.incl_injective.comp p'.restIncl_injective)))
      (hY ▸ p.image_rest_eq hu hui) (hY' ▸ p'.image_rest_eq hu' hui') hx
  let W : Manifold (k + 1) :=
    ⟨N, Subtype.val '' range u ∪ Subtype.val '' range u', (hc hu).union (hc hu'),
      fun _ hx => (key hx).1⟩
  let i (x : M) : W := ⟨u x, .inl ⟨_, ⟨x, rfl⟩, rfl⟩⟩
  let i' (x : M') : W := ⟨u' x, .inr ⟨_, ⟨x, rfl⟩, rfl⟩⟩
  have hval {w w' : W} (h : w = w') : w.1 = w'.1 := congrArg Subtype.val h
  refine ⟨W, ⟨p, p', i, i', (isPL_iff_val fun _ => rfl).1 hu, (isPL_iff_val fun _ => rfl).1 hu',
    fun x y hxy => hui (Subtype.ext (hval hxy)), fun x y hxy => hui' (Subtype.ext (hval hxy)), ?_,
    fun x x' => ⟨fun hx => (h x x').1 (Subtype.ext (hval hx)), fun hx =>
      Subtype.ext (congrArg (fun w => w.1) ((h x x').2 hx))⟩⟩, fun w => ⟨w.1, trivial⟩,
    isPL_inclusion (P := W.carrier) (Q := univ) (subset_univ _),
    fun x y hxy => Subtype.ext (congrArg (fun w => w.1) hxy), rfl, rfl, rfl, rfl⟩
  rintro ⟨-, ⟨-, ⟨x, rfl⟩, rfl⟩ | ⟨-, ⟨x, rfl⟩, rfl⟩⟩
  exacts [.inl ⟨x, rfl⟩, .inr ⟨x, rfl⟩]

/-- **Gluing a manifold to itself.**  Let `W` be `X`, glued to itself along two copies of `Y`.  With
a cylinder on `Y` in between, it is the union of `X` and this cylinder along both copies of `Y`. -/
theorem Gluing.exists_gluedAlong {k : ℕ} {X W : Manifold (k + 1)} (g : Gluing X W) {Z : Manifold k}
    {i j : g.seam → Z} (h : Manifold.IsSum i j) (p : BoundaryPart X Z) (hi : p.incl ∘ i = g.fst)
    (hj : p.incl ∘ j = g.snd) :
    ∃ (V : Manifold (k + 1)) (G : GluedAlong X (g.seam.cylinder .unit) Z V) (π : V → W),
      G.left = p ∧ (g.seam.cylinder .unit).incl ∘ G.right.incl ∘ i = g.seam.cylinderStart .unit ∧
        (g.seam.cylinder .unit).incl ∘ G.right.incl ∘ j = g.seam.cylinderEnd .unit ∧
          range ((g.seam.cylinder .unit).incl ∘ G.right.restIncl) =
            range (g.seam.cylinderSide .unit) ∧ IsPL π ∧ π ∘ G.inl = g.proj ∧
              π ∘ G.inr = g.proj ∘ X.incl ∘ g.fst ∘ g.seam.cylinderProj .unit := by
  obtain ⟨p', hi', hj', hs'⟩ := Manifold.exists_endsPart .unit h
  have hfst : Function.Injective (X.incl ∘ g.fst) := X.incl_injective.comp g.fst_injective
  have hne (y y') : X.incl (g.fst y) ≠ X.incl (g.snd y') := fun h =>
    disjoint_left.1 g.disjoint_range ⟨y, rfl⟩ ⟨y', (X.incl_injective h).symm⟩
  have hglue (y) : g.proj (X.incl (g.fst y)) = g.proj (X.incl (g.snd y)) :=
    (g.proj_eq_iff _ _).2 (.inr ⟨y, .inl ⟨rfl, rfl⟩⟩)
  obtain ⟨φ, hφ, hφ0, hφ1⟩ := exists_isPL_separating
    (isCompact_range (X.isPL_incl.comp g.isPL_fst).continuous).isClosed
    (isCompact_range (X.isPL_incl.comp g.isPL_snd).continuous).isClosed
    (disjoint_left.2 (by rintro _ ⟨y, rfl⟩ ⟨y', h⟩; exact hne y y' h.symm))
  let c (q : g.seam.cylinder .unit) : W := g.proj (X.incl (g.fst (g.seam.cylinderProj .unit q)))
  let u (x : X) : (univ : Set (Fin (W.ambientDim + 1) → ℝ)) :=
    ⟨Fin.cons (φ x).1 (g.proj x).1, trivial⟩
  let u' (q : g.seam.cylinder .unit) : (univ : Set (Fin (W.ambientDim + 1) → ℝ)) :=
    ⟨Fin.cons (g.seam.cylinderHeight .unit q).1 (c q).1, trivial⟩
  have hc : IsPL c :=
    g.isPL_proj.comp (X.isPL_incl.comp (g.isPL_fst.comp (g.seam.isPL_cylinderProj _)))
  have hu : IsPL u := isPL_cons hφ g.isPL_proj fun _ => rfl
  have hu' : IsPL u' := isPL_cons (g.seam.isPL_cylinderHeight _) hc fun _ => rfl
  have hφf (y) : (φ (X.incl (g.fst y))).1 = 0 := hφ0 _ ⟨y, rfl⟩
  have hφs (y) : (φ (X.incl (g.snd y))).1 = 1 := hφ1 _ ⟨y, rfl⟩
  have hcons {s t : ℝ} {x y : W} :
      (Fin.cons s x.1 : Fin (W.ambientDim + 1) → ℝ) = Fin.cons t y.1 ↔ s = t ∧ x = y :=
    Fin.cons_inj.trans (and_congr_right' Subtype.ext_iff.symm)
  have hval {x x' : (univ : Set (Fin (W.ambientDim + 1) → ℝ))} (h : x = x') : x.1 = x'.1 :=
    congrArg Subtype.val h
  have hui : Function.Injective u := fun x x' hx => by
    obtain ⟨h1, h2⟩ := hcons.1 (hval hx)
    rcases (g.proj_eq_iff _ _).1 h2 with h | ⟨y, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact h
    · exact (zero_ne_one ((hφf y).symm.trans (h1.trans (hφs y)))).elim
    · exact (one_ne_zero ((hφs y).symm.trans (h1.trans (hφf y)))).elim
  have hui' : Function.Injective u' := fun q q' hq => by
    obtain ⟨h1, h2⟩ := hcons.1 (hval hq)
    refine Manifold.cylinder_ext (Subtype.ext h1) ?_
    rcases (g.proj_eq_iff _ _).1 h2 with h | ⟨y, ⟨-, h⟩ | ⟨h, -⟩⟩
    exacts [hfst h, (hne _ _ h).elim, (hne _ _ h).elim]
  have hfi (y) : X.incl (p.incl (i y)) = X.incl (g.fst y) := congrArg X.incl (congrFun hi y)
  have hsj (y) : X.incl (p.incl (j y)) = X.incl (g.snd y) := congrArg X.incl (congrFun hj y)
  obtain ⟨V, G, e, he, -, rfl, rfl, hl, hr⟩ := PLBlob.exists_gluedAlong p p' hu hu' hui hui'
      fun x q => by
    constructor
    · intro hx
      obtain ⟨h1, h2⟩ := hcons.1 (hval hx)
      rcases (g.proj_eq_iff _ _).1 h2 with rfl | ⟨y, ⟨-, h⟩ | ⟨rfl, h⟩⟩
      · refine ⟨i (g.seam.cylinderProj _ q), (hfi _).symm, .trans ?_ (congrFun hi' _).symm⟩
        exact Manifold.cylinder_ext (Subtype.ext (h1.symm.trans (hφf _))) rfl
      · exact (hne _ _ h).elim
      · obtain rfl := hfst h
        refine ⟨j (g.seam.cylinderProj _ q), (hsj _).symm, .trans ?_ (congrFun hj' _).symm⟩
        exact Manifold.cylinder_ext (Subtype.ext (h1.symm.trans (hφs _))) rfl
    · rintro ⟨z, rfl, rfl⟩
      refine Subtype.ext (hcons.2 ?_)
      rcases IsSum.exists_left_or_right h z with ⟨y, rfl⟩ | ⟨y, rfl⟩
      · have h1 : (g.seam.cylinder .unit).incl (p'.incl (i y)) = _ := congrFun hi' y
        rw [hfi, h1]
        exact ⟨hφf y, rfl⟩
      · have h1 : (g.seam.cylinder .unit).incl (p'.incl (j y)) = _ := congrFun hj' y
        rw [hsj, h1]
        exact ⟨hφs y, (hglue y).symm⟩
  have hmem (w : V) : Fin.tail (e w).1 ∈ W.carrier := by
    rcases G.mem_or_mem w with ⟨x, rfl⟩ | ⟨q, rfl⟩
    · exact (congrArg Subtype.val (congrFun hl x) : (e (G.inl x)).1 = _) ▸ (g.proj x).2
    · exact (congrArg Subtype.val (congrFun hr q) : (e (G.inr q)).1 = _) ▸ (c q).2
  let τ (x : (univ : Set (Fin (W.ambientDim + 1) → ℝ))) : (univ : Set (Fin W.ambientDim → ℝ)) :=
    ⟨Fin.tail x.1, trivial⟩
  have hτ : IsPL τ := isPL_tail fun _ => rfl
  exact ⟨V, G, fun w => ⟨(τ (e w)).1, hmem w⟩, rfl, hi', hj', hs',
    (isPL_iff_val (f := τ ∘ e) fun _ => rfl).1 (hτ.comp he),
    funext fun x => Subtype.ext (congrArg (fun w => (τ w).1) (congrFun hl x)),
    funext fun q => Subtype.ext (congrArg (fun w => (τ w).1) (congrFun hr q))⟩

end PLBlob
