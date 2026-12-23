import Canon.Lemmas.EtaleDuality.EtaleRestriction

/-!
# Constant étale sheaves in terms of sections

An abelian étale sheaf is constant on an étale scheme `W` if and only if it has a group of sections
over `W` such that near every point every section is equal to exactly one section in this group.

## Main definitions

* `WebsterWilliamson.SmallSite.VanishesNear d x`: the section `d` vanishes near the point `x`.
* `WebsterWilliamson.SmallSite.IsBasisOver G Z C`: near every point over `Z`, every section is equal
  to exactly one section in `C`.

## Main results

* `WebsterWilliamson.SmallSite.nonempty_constantSheaf_iso`,
  `WebsterWilliamson.SmallSite.exists_isBasisOver_of_iso`: constant sheaves.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry Scheme

set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace WebsterWilliamson.SmallSite

variable {X : Scheme.{u}}

/-- Fibre products of étale schemes have the expected points. -/
theorem exists_etale_pullback {T T' S : X.Etale} (a : T' ⟶ T) (c : S ⟶ T) {x : T'.left}
    {s : S.left} (h : a.left x = c.left s) : ∃ (P : X.Etale) (p : P ⟶ T') (q : P ⟶ S) (z : P.left),
      p ≫ a = q ≫ c ∧ p.left z = x ∧ q.left z = s := by
  let p : pullback a.left c.left ⟶ T'.left := pullback.fst _ _
  let q : pullback a.left c.left ⟶ S.left := pullback.snd _ _
  obtain ⟨z, hx, hs⟩ := Pullback.exists_preimage_pullback x s h
  refine ⟨Etale.mk (p ≫ T'.hom), MorphismProperty.Over.homMk p, MorphismProperty.Over.homMk q ?_, z,
    MorphismProperty.Over.Hom.ext pullback.condition, hx, hs⟩
  refine (congrArg (q ≫ ·) (MorphismProperty.Over.w c)).symm.trans ?_
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ T.hom) pullback.condition).symm.trans ?_)
  exact (Category.assoc _ _ _).trans (congrArg (p ≫ ·) (MorphismProperty.Over.w a))

variable {G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}} {S T : X.Etale}

/-- A section of an étale sheaf vanishes near a point, if it vanishes on an étale neighbourhood of
the point. -/
def VanishesNear (d : G.obj.obj (op T)) (x : T.left) : Prop :=
  ∃ (S : X.Etale) (a : S ⟶ T), G.obj.map a.op d = 0 ∧ x ∈ Set.range a.left

theorem map_map {T' : X.Etale} (b : S ⟶ T) (a : T ⟶ T') (d : G.obj.obj (op T')) :
    G.obj.map b.op (G.obj.map a.op d) = G.obj.map (b ≫ a).op d :=
  (Functor.map_comp_apply G.obj a.op b.op d).symm

/-- The inverse image of a section vanishes near a point if and only if the section vanishes near
the image of the point. -/
theorem vanishesNear_map_iff {a : S ⟶ T} {d : G.obj.obj (op T)} {x : S.left} :
    VanishesNear (G.obj.map a.op d) x ↔ VanishesNear d (a.left x) := by
  constructor
  · rintro ⟨S', b, h, x, rfl⟩
    exact ⟨S', b ≫ a, by rwa [← map_map], x, rfl⟩
  · rintro ⟨S', b, h, s, hs⟩
    obtain ⟨P, p, q, z, e, rfl, rfl⟩ := exists_etale_pullback a b hs.symm
    refine ⟨P, p, ?_, z, rfl⟩
    rw [map_map, e, ← map_map, h, map_zero]

theorem vanishesNear_zero (x : T.left) : VanishesNear (0 : G.obj.obj (op T)) x :=
  ⟨T, 𝟙 T, map_zero _, x, rfl⟩

theorem VanishesNear.sub {d d' : G.obj.obj (op T)} {x : T.left} (h : VanishesNear d x)
    (h' : VanishesNear d' x) : VanishesNear (d - d') x := by
  obtain ⟨S, a, h, x, rfl⟩ := h
  obtain ⟨S', b, h₁, x, rfl⟩ := vanishesNear_map_iff.2 h'
  refine ⟨S', b ≫ a, ?_, x, rfl⟩
  rw [← map_map, map_sub, h, zero_sub, map_neg, h₁, neg_zero]

/-- A section vanishes, if it vanishes near all points. -/
theorem eq_zero_of_vanishesNear {d : G.obj.obj (op T)} (h : ∀ x, VanishesNear d x) : d = 0 := by
  let R : Sieve T :=
    { arrows _ a := G.obj.map a.op d = 0
      downward_closed {_ _ a} ha b := by rw [← map_map, ha, map_zero] }
  have hR : R ∈ X.smallEtaleTopology T := (ComplementaryLemmas.mem_smallEtaleTopology_iff _).2 h
  exact ((isSheaf_iff_isSheaf_of_type _ _).1 ((sheafCompose X.smallEtaleTopology
    (forget AddCommGrpCat.{u})).obj G).2 R hR).isSeparatedFor.ext
      fun _ a ha ↦ ha.trans (map_zero (G.obj.map a.op).hom).symm

/-- The image of a section that vanishes near a point vanishes near this point. -/
theorem VanishesNear.app {H : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}} (φ : G ⟶ H)
    {d : G.obj.obj (op T)} {x : T.left} (h : VanishesNear d x) :
    VanishesNear (φ.hom.app (op T) d) x := by
  obtain ⟨S, a, h, hx⟩ := h
  exact ⟨S, a, (NatTrans.naturality_apply φ.hom a.op d).symm.trans
    ((congrArg (φ.hom.app (op S)) h).trans (map_zero _)), hx⟩

theorem existsUnique_map_iff {A B : Type*} [AddGroup A] [AddGroup B] (e : A ≃+ B)
    (V : AddSubgroup A) (P : B → Prop) (Q : A → Prop) (h : ∀ a, P (e a) ↔ Q a) :
    (∃! w : V.map e.toAddMonoidHom, P w) ↔ ∃! v : V, Q v :=
  ((V.equivMapOfInjective e.toAddMonoidHom e.injective).toEquiv.existsUnique_congr
    fun {v} ↦ (h v).symm).symm

variable (G) in
/-- Near every point over `Z`, every section is equal to exactly one section in `C`. -/
def IsBasisOver (Z : Set X) (C : AddSubgroup (G.obj.obj (op T))) : Prop :=
  ∀ ⦃S : X.Etale⦄ (a : S ⟶ T) (d : G.obj.obj (op S)) (x : S.left), S.hom x ∈ Z →
    ∃! c : C, VanishesNear (d - G.obj.map a.op c) x

/-- Different sections in such a group are different near every point over `Z`. -/
theorem IsBasisOver.eq {Z : Set X} {C : AddSubgroup (G.obj.obj (op T))} (hC : IsBasisOver G Z C)
    (a : S ⟶ T) {x : S.left} (hx : S.hom x ∈ Z) {c c' : C}
    (h : VanishesNear (G.obj.map a.op c - G.obj.map a.op c') x) : c = c' :=
  (hC a (G.obj.map a.op c) x hx).unique (by rw [sub_self]; exact vanishesNear_zero x) h

variable {W : X.Etale}

/-- An étale scheme over `W`, with its map to `W`. -/
abbrev composeHom (Z : W.left.Etale) : W.hom.etaleCompose.obj Z ⟶ W :=
  MorphismProperty.Over.homMk Z.hom rfl

theorem composeHom_comp {Z Z' : W.left.Etale} (f : Z ⟶ Z') :
    W.hom.etaleCompose.map f ≫ composeHom Z' = composeHom Z :=
  MorphismProperty.Over.Hom.ext (MorphismProperty.Over.w f)

/-- Étale schemes over `X` with a map to `W` come from the étale site of `W`. -/
theorem exists_etaleCompose_iso (a : S ⟶ W) :
    ∃ (Z : W.left.Etale) (e : W.hom.etaleCompose.obj Z ≅ S), e.hom ≫ a = composeHom Z := by
  let a' : S.left ⟶ W.left := a.left
  have : Etale a' := inferInstanceAs (Etale a.left)
  refine ⟨Etale.mk a', MorphismProperty.Over.isoMk (Iso.refl S.left) ?_, ?_⟩
  · exact (Category.id_comp _).trans (MorphismProperty.Over.w a).symm
  · exact MorphismProperty.Over.Hom.ext (Category.id_comp _)

/-- A sheaf is constant on `W`, if near every point every section is equal to exactly one section in
a group of sections over `W`. -/
theorem nonempty_constantSheaf_iso {C : AddSubgroup (G.obj.obj (op W))}
    (hC : IsBasisOver G Set.univ C) : Nonempty (W.hom.etaleCompose.op ⋙ G.obj ≅
      ((constantSheaf W.left.smallEtaleTopology AddCommGrpCat.{u}).obj (.of C)).obj) := by
  let j : W.left ⟶ X := W.hom
  have : Etale j := inferInstanceAs (Etale W.hom)
  let H := (j.etaleCompose.sheafPushforwardContinuous AddCommGrpCat.{u} W.left.smallEtaleTopology
    X.smallEtaleTopology).obj G
  let φ : (Functor.const _).obj (AddCommGrpCat.of C) ⟶ H.obj :=
    { app Z := AddCommGrpCat.ofHom ((G.obj.map (composeHom Z.unop).op).hom.comp C.subtype)
      naturality Z Z' f := AddCommGrpCat.hom_ext (AddMonoidHom.ext fun (c : C) ↦
        congr(G.obj.map ($(composeHom_comp f.unop)).op (c : G.obj.obj (op W))).symm.trans
          (map_map _ _ _).symm) }
  have : Presheaf.IsLocallyInjective W.left.smallEtaleTopology φ := ⟨fun {Z} (c c' : C) h ↦
    (ComplementaryLemmas.mem_smallEtaleTopology_iff _).2 fun z ↦ by
      have h : G.obj.map (composeHom Z.unop).op c = G.obj.map (composeHom Z.unop).op c' := h
      have hc : c = c' := hC.eq (composeHom Z.unop) (x := z) trivial
        (by rw [h, sub_self]; exact vanishesNear_zero _)
      exact ⟨Z.unop, 𝟙 _, congrArg _ hc, z, rfl⟩⟩
  have : Presheaf.IsLocallySurjective W.left.smallEtaleTopology φ := ⟨fun {Z}
      (d : G.obj.obj (op (W.hom.etaleCompose.obj Z))) ↦
    (ComplementaryLemmas.mem_smallEtaleTopology_iff _).2 fun z ↦ by
      obtain ⟨c, ⟨S, a, h, x, rfl⟩, -⟩ := hC (composeHom Z) d z trivial
      obtain ⟨Z', e, he⟩ := exists_etaleCompose_iso (a ≫ composeHom Z)
      have hw : (e.hom ≫ a).left ≫ Z.hom = Z'.hom := congr(($he).left)
      let b : Z' ⟶ Z := MorphismProperty.Over.homMk (e.hom ≫ a).left hw
      have hb : W.hom.etaleCompose.map b = e.hom ≫ a := rfl
      refine ⟨Z', b, ⟨c, ?_⟩, e.inv.left x, congr(a.left (($e.inv_hom_id).left x))⟩
      have h' : G.obj.map (W.hom.etaleCompose.map b).op
          (d - G.obj.map (composeHom Z).op c) = 0 := by
        rw [hb, ← map_map, h, map_zero]
      rw [map_sub, sub_eq_zero, map_map, composeHom_comp] at h'
      exact h'.symm⟩
  have := (W.left.smallEtaleTopology.W_iff φ).1
    (W.left.smallEtaleTopology.W_of_isLocallyBijective φ)
  exact ⟨(sheafToPresheaf _ _).mapIso
    ((asIso ((sheafificationAdjunction W.left.smallEtaleTopology _).counit.app H)).symm ≪≫
      (asIso ((presheafToSheaf W.left.smallEtaleTopology _).map φ)).symm)⟩

/-- A sheaf that is constant on `W` has a group of sections over `W`, such that near every point
every section is equal to exactly one section in this group. -/
theorem exists_isBasisOver_of_iso {M : AddCommGrpCat.{u}} (e : W.hom.etaleCompose.op ⋙ G.obj ≅
      ((constantSheaf W.left.smallEtaleTopology AddCommGrpCat.{u}).obj M).obj) :
    ∃ C : AddSubgroup (G.obj.obj (op W)), IsBasisOver G Set.univ C := by
  let J := W.left.smallEtaleTopology
  let τ : (Functor.const _).obj M ⟶ ((constantSheaf J AddCommGrpCat.{u}).obj M).obj :=
    toSheafify J _
  have : Presheaf.IsLocallyInjective J τ :=
    inferInstanceAs (Presheaf.IsLocallyInjective J (toSheafify J _))
  have : Presheaf.IsLocallySurjective J τ :=
    inferInstanceAs (Presheaf.IsLocallySurjective J (toSheafify J _))
  let ψ : (Functor.const _).obj M ⟶ W.hom.etaleCompose.op ⋙ G.obj := τ ≫ e.inv
  have h₁ : Presheaf.IsLocallyInjective J ψ := inferInstance
  have h₂ : Presheaf.IsLocallySurjective J ψ := inferInstance
  let i : W ⟶ W.hom.etaleCompose.obj (Etale.mk (𝟙 W.left)) := MorphismProperty.Over.homMk (𝟙 _)
    ((Category.id_comp _).trans (Category.id_comp _))
  let γ : M →+ G.obj.obj (op W) := (G.obj.map i.op).hom.comp (ψ.app (op (Etale.mk (𝟙 W.left)))).hom
  have hγ (Z : W.left.Etale) (m : M) : G.obj.map (composeHom Z).op (γ m) = ψ.app (op Z) m := by
    let t : Z ⟶ Etale.mk (𝟙 W.left) := MorphismProperty.Over.homMk Z.hom (Category.comp_id _)
    have ht : composeHom Z ≫ i = W.hom.etaleCompose.map t :=
      MorphismProperty.Over.Hom.ext (Category.comp_id _)
    refine (map_map _ _ _).trans ?_
    rw [ht]
    exact (NatTrans.naturality_apply ψ t.op m).symm
  have key {S : X.Etale} (a : S ⟶ W) (x : S.left) (m : M)
      (h : VanishesNear (G.obj.map a.op (γ m)) x) : m = 0 := by
    obtain ⟨S', b, h, x, rfl⟩ := h
    obtain ⟨Z, e, he⟩ := exists_etaleCompose_iso (b ≫ a)
    have h₃ : ψ.app (op Z) m = ψ.app (op Z) 0 := by
      rw [← hγ, ← he, ← map_map, ← map_map, h, map_zero, map_zero]
    exact ((ComplementaryLemmas.mem_smallEtaleTopology_iff _).1
      (Presheaf.equalizerSieve_mem J ψ m 0 h₃) (e.inv.left x)).choose_spec.choose_spec.1
  refine ⟨γ.range, fun S a d x _ ↦ ?_⟩
  obtain ⟨Z, e, he⟩ := exists_etaleCompose_iso a
  obtain ⟨Z', b, ⟨(m : M), hm⟩, z, hz⟩ := (ComplementaryLemmas.mem_smallEtaleTopology_iff _).1
    (Presheaf.imageSieve_mem J ψ (G.obj.map e.hom.op d)) (e.inv.left x)
  have hd : VanishesNear (d - G.obj.map a.op (γ m)) x := by
    refine ⟨_, W.hom.etaleCompose.map b ≫ e.hom, ?_, z, ?_⟩
    · rw [map_sub, map_map, Category.assoc, he, composeHom_comp, hγ, hm, sub_eq_zero]
      exact (map_map _ _ _).symm
    · exact (congrArg e.hom.left hz).trans congr(($e.inv_hom_id).left x)
  refine ⟨⟨γ m, m, rfl⟩, hd, ?_⟩
  rintro ⟨_, m', rfl⟩ h
  refine Subtype.ext (congrArg γ (sub_eq_zero.1 (key a x (m' - m) ?_)))
  have := hd.sub h
  rwa [sub_sub_sub_cancel_left, ← map_sub, ← map_sub] at this

end WebsterWilliamson.SmallSite
