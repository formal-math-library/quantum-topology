import Canon.Lemmas.Supergeometry.HomCover
import Canon.Lemmas.Supergeometry.LocalIso

/-!
# Supermanifolds as unions of two open subsets

## Main definitions

* `Supermanifold.IsUnion a b i j`: the supermanifold `M` is covered by the images of the open
  embeddings `a : A → M` and `b : B → M`, which intersect in `W`.

## Main results

* `Supermanifold.IsUnion.existsUnique_hom`: then `M` is a pushout.
-/

open TopologicalSpace Set Topology

noncomputable section

universe u

namespace Supermanifold

variable {A B W M N T : Supermanifold.{u}}

namespace Hom.IsOpenEmbeddingOn

variable {a : Hom A M} {i : Hom W A}

theorem isOpenEmbedding (h : a.IsOpenEmbeddingOn ⊤) : IsOpenEmbedding a :=
  h.1.comp (Homeomorph.Set.univ A.space).symm.isOpenEmbedding

/-- Morphisms to the image come from exactly one morphism. -/
theorem existsUnique (h : a.IsOpenEmbeddingOn ⊤) (k : Hom T M) (hk : ∀ t, k t ∈ range a) :
    ∃! g : Hom T A, a.comp g = k := by
  obtain ⟨g, hg, hu⟩ := h.2 T k fun t => by
    obtain ⟨x, hx⟩ := hk t
    exact ⟨x, trivial, hx⟩
  exact ⟨g, hg.2, fun g' hg' => hu g' ⟨fun _ => trivial, hg'⟩⟩

theorem cancel (h : a.IsOpenEmbeddingOn ⊤) {g g' : Hom T A} (e : a.comp g = a.comp g') : g = g' :=
  h.hom_ext (fun _ => trivial) (fun _ => trivial) e

theorem of_existsUnique (h : IsOpenEmbedding a)
    (h' : ∀ (T : Supermanifold.{u}) (k : Hom T M), (∀ t, k t ∈ range a) →
      ∃! g : Hom T A, a.comp g = k) : a.IsOpenEmbeddingOn ⊤ := by
  refine ⟨h.comp (Opens.isOpenEmbedding' ⊤), fun T k hk => ?_⟩
  obtain ⟨g, hg, hu⟩ := h' T k fun t => by
    obtain ⟨x, -, hx⟩ := hk t
    exact ⟨x, hx⟩
  exact ⟨g, ⟨fun _ => trivial, hg⟩, fun g' hg' => hu g' hg'.2⟩

/-- An injective morphism that is an open embedding near each point is an open embedding. -/
theorem of_injective (ha : Function.Injective a)
    (h : ∀ x, ∃ U : Opens A.space, x ∈ U ∧ a.IsOpenEmbeddingOn U) : a.IsOpenEmbeddingOn ⊤ := by
  choose U hxU hU using h
  refine of_existsUnique (IsLocalHomeomorph.isOpenEmbedding_of_injective
    (isLocalHomeomorph_iff_isOpenEmbedding_restrict.2 fun x =>
      ⟨U x, (U x).2.mem_nhds (hxU x), (hU x).1⟩) ha) fun T k hk => ?_
  choose x hx using hk
  let O (t : T.space) : Opens T.space :=
    ⟨k ⁻¹' (a '' U (x t)), (hU (x t)).isOpen_image.preimage k.toContinuousMap.continuous⟩
  have hO (t : T.space) : t ∈ O t := ⟨x t, hxU _, hx t⟩
  choose g hg hgk using fun t => ((hU (x t)).2 _ (k.comp (T.incl (O t))) fun s => s.2).exists
  have key {Y : Supermanifold.{u}} {t} (j : Hom Y (T.sub (O t))) {m : Hom Y A}
      (hm : a.comp m = k.comp ((T.incl (O t)).comp j)) : m = (g t).comp j := by
    have e := hm.trans (congrArg (Hom.comp · j) (hgk t)).symm
    have hy (y) : m y = g t (j y) := ha (congrArg (fun f : Hom Y M => f y) e)
    exact (hU (x t)).hom_ext (fun y => (hy y).symm ▸ hg t _) (fun y => hg t _) e
  have hcov {N : Supermanifold.{u}} {m m' : Hom T N}
      (h : ∀ t, m.comp (T.incl (O t)) = m'.comp (T.incl (O t))) : m = m' :=
    (existsUnique_hom_of_cover (fun t => ⟨t, hO t⟩) (fun t => m'.comp (T.incl (O t))) fun t t' => by
      rw [Hom.comp_assoc, Hom.comp_assoc, incl_comp_inclusion, incl_comp_inclusion]).unique h
        fun t => rfl
  obtain ⟨l, hl, -⟩ := existsUnique_hom_of_cover (fun t => ⟨t, hO t⟩) g fun t t' =>
    key _ ((congrArg (Hom.comp · _) (hgk t)).trans (congrArg k.comp
      ((incl_comp_inclusion inf_le_left).trans (incl_comp_inclusion inf_le_right).symm)))
  exact ⟨l, hcov fun t => (congrArg a.comp (hl t)).trans (hgk t), fun m hm => hcov fun t =>
    (key (m := m.comp (T.incl (O t))) (.id _) (congrArg (Hom.comp · (T.incl (O t))) hm)).trans
      (hl t).symm⟩

theorem comp (h : a.IsOpenEmbeddingOn ⊤) (hi : i.IsOpenEmbeddingOn ⊤) :
    (a.comp i).IsOpenEmbeddingOn ⊤ := by
  refine of_existsUnique (h.isOpenEmbedding.comp hi.isOpenEmbedding) fun T k hk => ?_
  obtain ⟨g, rfl, -⟩ := h.existsUnique k fun t => by
    obtain ⟨x, hx⟩ := hk t
    exact ⟨_, hx⟩
  obtain ⟨l, rfl, -⟩ := hi.existsUnique g fun t => by
    obtain ⟨x, hx⟩ := hk t
    exact ⟨x, h.isOpenEmbedding.injective hx⟩
  exact ⟨l, rfl, fun l' e => hi.cancel (h.cancel e)⟩

/-- An open embedding identifies the functions on an open subset of its image with the functions on
the preimage. -/
theorem bijective_pullback (h : a.IsOpenEmbeddingOn ⊤) {V : Opens M.space}
    (hV : (V : Set M.space) ⊆ range a) : Function.Bijective (a.pullback V) := by
  obtain ⟨σ, hσ, -⟩ := h.existsUnique (M.incl V) fun t => hV t.2
  have hσ' (t : V) : a (σ t) = t.1 := congrArg (fun k : Hom (M.sub V) M => k t) hσ
  let V' : Opens A.space := Opens.comap a.toContinuousMap V
  let k : Hom (A.sub V') (M.sub V) := (a.comp (A.incl V')).lift fun t => t.2
  have hk : σ.comp k = A.incl V' :=
    h.cancel ((congrArg (Hom.comp · k) hσ).trans (incl_comp_lift _ _))
  have h₁ : ⊤ ≤ Opens.comap σ.toContinuousMap V' := fun t _ => (congrArg (· ∈ V) (hσ' t)).mpr t.2
  have hT {Y : Supermanifold.{u}} {O : Opens Y.space} : O ≤ subImage (⊤ : Opens O) :=
    fun x hx => ⟨⟨x, hx⟩, trivial, rfl⟩
  refine Function.bijective_iff_has_inverse.2 ⟨fun s => M.restrict hT (σ.pullTo h₁ s), fun x => ?_,
    fun s => ?_⟩
  · have e : (σ.pullTo h₁).comp (a.pullback V) = (M.incl V).pullTo fun t _ => t.2 := by
      refine SuperCommAlgebra.Hom.ext (funext fun x => ?_)
      refine (congrArg (σ.pullTo h₁) (A.restrict_refl _ (a.pullback V x))).symm.trans ?_
      exact congrArg (fun r : SuperCommAlgebra.Hom _ _ => r x)
        ((a.pullTo_comp_pullTo σ le_rfl h₁).trans (Hom.pullTo_congr hσ _ _))
    refine (congrArg (fun r : SuperCommAlgebra.Hom _ _ => M.restrict hT (r x)) e).trans ?_
    exact (congrArg (M.restrict hT) (M.restrict_restrict _ _ x)).trans
      ((M.restrict_restrict _ _ x).trans (M.restrict_refl _ x))
  · have e : a.pullback V (M.restrict hT (σ.pullTo h₁ s)) =
        A.restrict hT (k.pullTo (V := ⊤) (W := ⊤) le_top (σ.pullTo h₁ s)) := by
      refine (a.pullback_restrict hT _).trans ?_
      exact (((congrArg (A.restrict hT) (A.restrict_restrict _ _ _)).trans
        (A.restrict_restrict _ _ _)).trans (A.restrict_restrict _ _ _)).symm
    refine e.trans ((congrArg (fun r : SuperCommAlgebra.Hom _ _ => A.restrict hT (r s))
      ((σ.pullTo_comp_pullTo k h₁ le_top).trans (Hom.pullTo_congr hk _ fun t _ => t.2))).trans ?_)
    exact (congrArg (A.restrict hT) (A.restrict_restrict _ _ s)).trans
      ((A.restrict_restrict _ _ s).trans (A.restrict_refl _ s))

end Hom.IsOpenEmbeddingOn

/-- A morphism that is an open embedding of the spaces and bijective on the functions on the open
subsets of its image is an open embedding. -/
theorem Hom.isOpenEmbeddingOn_of_bijective {a : Hom A M} (ha : IsOpenEmbedding a)
    (hb : ∀ V : Opens M.space, (V : Set M.space) ⊆ range a → Function.Bijective (a.pullback V)) :
    a.IsOpenEmbeddingOn ⊤ := by
  let V : Opens A.space → Opens M.space := fun W => ⟨a '' W, ha.isOpenMap _ W.2⟩
  have hV (W) : W = Opens.comap a.toContinuousMap (V W) :=
    Opens.ext (preimage_image_eq _ ha.injective).symm
  let p (W) : SuperCommAlgebra.Hom (M.functions (V W)) (A.functions W) := a.pullTo (hV W).le
  have hp (W) : Function.Bijective (p W) :=
    (FurtherNotions.Superfamily.functionsEquiv A (hV W).symm).bijective.comp
      (hb _ (image_subset_range _ _))
  have hm {W W'} (h : W ≤ W') : V W ≤ V W' := image_mono h
  have hr {W W'} (h : W ≤ W') (x) : p W (M.restrict (hm h) x) = A.restrict h (p W' x) :=
    congrArg (fun r : SuperCommAlgebra.Hom _ _ => r x)
      ((a.pullTo_comp_restrict (hV W).le (hm h)).trans (a.restrict_comp_pullTo (hV W').le h).symm)
  refine .of_existsUnique ha fun T k hk => existsUnique_of_exists_of_unique ?_ ?_
  · choose h hh using hk
    have hc : Continuous h := ha.continuous_iff.2 (by
      rw [show a ∘ h = k from funext hh]
      exact k.toContinuousMap.continuous)
    have hl (W) : Opens.comap ⟨h, hc⟩ W ≤ Opens.comap k.toContinuousMap (V W) := fun t ht =>
      ⟨h t, ht, hh t⟩
    let e (W) : M.functions (V W) ≃ₐ[ℝ] A.functions W := AlgEquiv.ofBijective (p W).toAlgHom (hp W)
    refine ⟨{
      toContinuousMap := ⟨h, hc⟩
      pullback := fun W =>
        { toAlgHom := (k.pullTo (hl W)).toAlgHom.comp (e W).symm.toAlgHom
          map_parity := fun b => ?_ }
      pullback_restrict := fun {W W'} hW b => ?_ }, ?_⟩
    · obtain ⟨x, rfl⟩ := (e W).surjective b
      have h : (e W).symm ((A.functions W).parity (e W x)) = (M.functions _).parity x :=
        (e W).symm_apply_eq.2 ((p W).map_parity x).symm
      refine (congrArg (k.pullTo (hl W)) h).trans (((k.pullTo (hl W)).map_parity x).trans ?_)
      exact congrArg (fun y => (T.functions _).parity (k.pullTo (hl W) y))
        ((e W).symm_apply_apply x).symm
    · obtain ⟨x, rfl⟩ := (e W').surjective b
      have h : (e W).symm (A.restrict hW (e W' x)) = M.restrict (hm hW) x :=
        (e W).symm_apply_eq.2 (hr hW x).symm
      refine (congrArg (k.pullTo (hl W)) h).trans (Eq.trans ?_
        (congrArg (fun y => T.restrict _ (k.pullTo (hl W') y)) ((e W').symm_apply_apply x).symm))
      exact congrArg (fun r : SuperCommAlgebra.Hom _ _ => r x) ((k.pullTo_comp_restrict (hl W)
        (hm hW)).trans (k.restrict_comp_pullTo (hl W') fun t ht => hW ht).symm)
    · refine Hom.ext_of_pullback (ContinuousMap.ext hh) fun Q x => ?_
      have hQ : V (Opens.comap a.toContinuousMap Q) ≤ Q := image_preimage_subset _ _
      have h : (e _).symm (a.pullback Q x) = M.restrict hQ x := (e _).symm_apply_eq.2 <|
        (A.restrict_refl _ _).symm.trans (congrArg (fun r : SuperCommAlgebra.Hom _ _ => r x)
          (a.pullTo_comp_restrict (hV _).le hQ)).symm
      exact (congrArg (k.pullTo (hl _)) h).trans (congrArg (fun r : SuperCommAlgebra.Hom _ _ => r x)
        (k.pullTo_comp_restrict (hl _) hQ))
  · intro h h' e₁ e₂
    have e := e₁.trans e₂.symm
    have hc : h.toContinuousMap = h'.toContinuousMap := ContinuousMap.ext fun t =>
      ha.injective (congrArg (fun k : Hom T M => k t) e)
    refine Hom.ext_of_pullback hc fun W b => ?_
    obtain ⟨x, rfl⟩ := (hp W).2 b
    have hW : Opens.comap h.toContinuousMap W ≤ Opens.comap h'.toContinuousMap W := hc ▸ le_rfl
    refine (T.restrict_refl _ _).symm.trans ?_
    exact congrArg (fun r : SuperCommAlgebra.Hom _ _ => r x)
      ((a.pullTo_comp_pullTo h (hV W).le le_rfl).trans ((Hom.pullTo_congr e _ _).trans
        (a.pullTo_comp_pullTo h' (hV W).le hW).symm))

/-- The supermanifold `M` is covered by the images of the open embeddings `a` and `b`, which
intersect in `W`. -/
structure IsUnion (a : Hom A M) (b : Hom B M) (i : Hom W A) (j : Hom W B) : Prop where
  comm : a.comp i = b.comp j
  left : a.IsOpenEmbeddingOn ⊤
  right : b.IsOpenEmbeddingOn ⊤
  inter : i.IsOpenEmbeddingOn ⊤
  cover : range a ∪ range b = univ
  inter_subset : range a ∩ range b ⊆ range (a.comp i)

namespace IsUnion

variable {a : Hom A M} {b : Hom B M} {i : Hom W A} {j : Hom W B}

theorem symm (h : IsUnion a b i j) (hj : j.IsOpenEmbeddingOn ⊤) : IsUnion b a j i :=
  ⟨h.comm.symm, h.right, h.left, hj, (union_comm _ _).trans h.cover, fun _ hx =>
    h.comm ▸ h.inter_subset hx.symm⟩

variable (h : IsUnion a b i j)

include h

theorem apply_eq_iff {x : A.space} {y : B.space} : a x = b y ↔ ∃ w, i w = x ∧ j w = y := by
  have hc : ∀ w, a (i w) = b (j w) := fun w => congrArg (fun k : Hom W M => k w) h.comm
  refine ⟨fun e => ?_, ?_⟩
  · obtain ⟨w, hw⟩ := h.inter_subset ⟨⟨x, rfl⟩, ⟨y, e.symm⟩⟩
    exact ⟨w, h.left.isOpenEmbedding.injective hw,
      h.right.isOpenEmbedding.injective ((hc w).symm.trans (hw.trans e))⟩
  · rintro ⟨w, rfl, rfl⟩
    exact hc w

/-- Morphisms on the two parts that agree on the intersection come from exactly one morphism. -/
theorem existsUnique_hom {f : Hom A N} {g : Hom B N} (hfg : f.comp i = g.comp j) :
    ∃! s : Hom M N, s.comp a = f ∧ s.comp b = g := by
  let U₁ : Opens M.space := ⟨range a, h.left.isOpenEmbedding.isOpen_range⟩
  let U₂ : Opens M.space := ⟨range b, h.right.isOpenEmbedding.isOpen_range⟩
  obtain ⟨σ, hσ, -⟩ := h.left.existsUnique (M.incl U₁) fun t => t.2
  obtain ⟨τ, hτ, -⟩ := h.right.existsUnique (M.incl U₂) fun t => t.2
  have e {O : Opens M.space} (h₁ : O ≤ U₁) (h₂ : O ≤ U₂) :
      (f.comp σ).comp (M.inclusion h₁) = (g.comp τ).comp (M.inclusion h₂) := by
    obtain ⟨ρ, hρ, -⟩ := (h.left.comp h.inter).existsUnique (M.incl O) fun t =>
      h.inter_subset ⟨h₁ t.2, h₂ t.2⟩
    have e₁ : σ.comp (M.inclusion h₁) = i.comp ρ := h.left.cancel
      ((congrArg (Hom.comp · _) hσ).trans ((incl_comp_inclusion h₁).trans hρ.symm))
    have e₂ : τ.comp (M.inclusion h₂) = j.comp ρ := h.right.cancel
      ((congrArg (Hom.comp · _) hτ).trans ((incl_comp_inclusion h₂).trans
        (hρ.symm.trans (congrArg (Hom.comp · ρ) h.comm))))
    exact (congrArg f.comp e₁).trans ((congrArg (Hom.comp · ρ) hfg).trans (congrArg g.comp e₂).symm)
  obtain ⟨s, hs, hu⟩ := existsUnique_hom_of_cover (ι := ULift.{u} Bool)
    (O := fun k => match k with | ⟨false⟩ => U₁ | ⟨true⟩ => U₂) (fun x => by
      rcases h.cover.ge (mem_univ x) with hx | hx
      exacts [⟨⟨false⟩, hx⟩, ⟨⟨true⟩, hx⟩])
    (fun k => match k with | ⟨false⟩ => f.comp σ | ⟨true⟩ => g.comp τ) fun k l => by
      obtain ⟨_ | _⟩ := k <;> obtain ⟨_ | _⟩ := l
      exacts [rfl, e _ _, (e _ _).symm, rfl]
  have h₁ : s.comp (M.incl U₁) = f.comp σ := hs ⟨false⟩
  have h₂ : s.comp (M.incl U₂) = g.comp τ := hs ⟨true⟩
  have ha : σ.comp (a.lift fun x => ⟨x, rfl⟩) = .id A := h.left.cancel
    ((congrArg (Hom.comp · _) hσ).trans (incl_comp_lift _ _))
  have hb : τ.comp (b.lift fun x => ⟨x, rfl⟩) = .id B := h.right.cancel
    ((congrArg (Hom.comp · _) hτ).trans (incl_comp_lift _ _))
  refine ⟨s, ⟨?_, ?_⟩, fun t ht => hu t fun k => ?_⟩
  · refine (congrArg s.comp (incl_comp_lift a (U := U₁) fun x => ⟨x, rfl⟩)).symm.trans ?_
    exact (congrArg (Hom.comp · _) h₁).trans (congrArg f.comp ha)
  · refine (congrArg s.comp (incl_comp_lift b (U := U₂) fun x => ⟨x, rfl⟩)).symm.trans ?_
    exact (congrArg (Hom.comp · _) h₂).trans (congrArg g.comp hb)
  · obtain ⟨_ | _⟩ := k
    · exact (congrArg t.comp hσ).symm.trans (congrArg (Hom.comp · σ) ht.1)
    · exact (congrArg t.comp hτ).symm.trans (congrArg (Hom.comp · τ) ht.2)

end IsUnion

end Supermanifold

end
