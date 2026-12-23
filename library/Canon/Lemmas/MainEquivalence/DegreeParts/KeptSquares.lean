import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.KeptCouniversal

/-!
# Squares of functors that keep couniversal arrows

An arrow `a : F M ⟶ V` is couniversal for a functor `F` when every arrow from a value of `F` to `V`
factors through it in one way.  Strict squares that keep these arrows can be put beside and above
each other.  Fully faithful functors and equivalences give such squares.

Original citation: Mac Lane, Categories for the Working Mathematician.
See more: Adámek, Herrlich and Strecker, Abstract and Concrete Categories: The Joy of Cats,
Definition 8.40.

## Main results

* `MainEquivalence.keepsCounits_paste`, `MainEquivalence.keepsCounits_of_paste`: squares beside each
  other.
* `MainEquivalence.keepsCounits_comp`: squares above each other.
* `MainEquivalence.keepsCounits_of_fullyFaithful`, `MainEquivalence.keepsCounits_of_isEquivalence`.
* `MainEquivalence.bijective_of_squares`, `MainEquivalence.bijective_of_bijective_map`,
  `MainEquivalence.exists_bijective_of_equivalences`: arrows from the values of two functors.
-/

open CategoryTheory SatakeTheory SatakeTheory.CoarseFunctor

namespace MainEquivalence

variable {𝓐 𝓑 𝓒 𝓐' 𝓑' 𝓒' 𝓐'' 𝓑'' : Type*} [Category* 𝓐] [Category* 𝓑] [Category* 𝓒] [Category* 𝓐']
  [Category* 𝓑'] [Category* 𝓒'] [Category* 𝓐''] [Category* 𝓑''] {F : 𝓐 ⥤ 𝓑} {F' : 𝓐' ⥤ 𝓑'}
  {F'' : 𝓐'' ⥤ 𝓑''} {s : 𝓐 ⥤ 𝓐'} {t : 𝓑 ⥤ 𝓑'} {s' : 𝓐' ⥤ 𝓐''} {t' : 𝓑' ⥤ 𝓑''}

/-- Squares that keep the couniversal arrows to an object keep those to isomorphic ones. -/
theorem keepsCounits_of_iso {θ : F ⋙ t ≅ s ⋙ F'} {V V' : 𝓑} (h : KeepsCounits θ V) (i : V ≅ V') :
    KeepsCounits θ V' := fun M a ha N => by
  refine Eq.mp (congrArg Function.Bijective (funext fun f => ?_))
    ((t.mapIso i).homToEquiv.bijective.comp (h (a ≫ i.inv) (fun N => ?_) N))
  · simp
  · refine Eq.mp (congrArg Function.Bijective (funext fun f => ?_))
      (i.symm.homToEquiv.bijective.comp (ha N))
    simp

/-- **Squares beside each other** keep couniversal arrows. -/
theorem keepsCounits_paste {e : F ⋙ t = s ⋙ F'} {e' : F' ⋙ t' = s' ⋙ F''} {V : 𝓑}
    (h : KeepsCounits (eqToIso e) V) (h' : KeepsCounits (eqToIso e') (t.obj V)) {t₁ : 𝓑 ⥤ 𝓑''}
    (ht : t ⋙ t' = t₁) {s₁ : 𝓐 ⥤ 𝓐''} (hs : s ⋙ s' = s₁) (e₁ : F ⋙ t₁ = s₁ ⋙ F'') :
    KeepsCounits (eqToIso e₁) V := fun M a ha N => by
  subst ht hs
  refine Eq.mp (congrArg Function.Bijective (funext fun f => ?_)) (h' _ (h a ha) N)
  simp [eqToHom_map]

/-- The second of two squares beside each other keeps the couniversal arrows that the first does,
if the outer square keeps them. -/
theorem keepsCounits_of_paste {e : F ⋙ t = s ⋙ F'} {e' : F' ⋙ t' = s' ⋙ F''} {V : 𝓑} {M : 𝓐}
    {a : F.obj M ⟶ V} (ha : ∀ N, Function.Bijective fun f : N ⟶ M => F.map f ≫ a)
    (h : KeepsCounits (eqToIso e) V) {t₁ : 𝓑 ⥤ 𝓑''} (ht : t ⋙ t' = t₁) {s₁ : 𝓐 ⥤ 𝓐''}
    (hs : s ⋙ s' = s₁) {e₁ : F ⋙ t₁ = s₁ ⋙ F''} (h₁ : KeepsCounits (eqToIso e₁) V) :
    KeepsCounits (eqToIso e') (t.obj V) := by
  subst ht hs
  refine keepsCouniversal_of_one (h a ha) fun N => ?_
  refine Eq.mp (congrArg Function.Bijective (funext fun f => ?_)) (h₁ a ha N)
  simp [eqToHom_map]

/-- **A fully faithful functor** keeps couniversal arrows. -/
theorem keepsCounits_of_fullyFaithful [t.Full] [t.Faithful] {F₁ : 𝓐 ⥤ 𝓑'} {s₁ : 𝓐 ⥤ 𝓐}
    (hs : s₁ = 𝟭 𝓐) (e : F ⋙ t = s₁ ⋙ F₁) (V : 𝓑) : KeepsCounits (eqToIso e) V :=
  fun M a ha N => by
  subst hs
  obtain rfl : F ⋙ t = F₁ := e
  refine Eq.mp (congrArg Function.Bijective (funext fun f => ?_))
    (Function.Bijective.comp (g := fun x : F.obj N ⟶ V => t.map x)
      ⟨t.map_injective, t.map_surjective⟩ (ha N))
  simp

/-- **Equivalences** keep couniversal arrows. -/
theorem keepsCounits_of_isEquivalence [s.IsEquivalence] [t.Full] [t.Faithful] (e : F ⋙ t = s ⋙ F')
    (V : 𝓑) : KeepsCounits (eqToIso e) V := fun M a ha N => by
  refine Eq.mp (congrArg Function.Bijective (funext fun f => ?_))
    ((couniversal_iff_of_equivalences (eqToIso e.symm) a).2 ha N)
  simp

/-- **Squares above each other** keep couniversal arrows. -/
theorem keepsCounits_comp {G : 𝓑 ⥤ 𝓒} {G' : 𝓑' ⥤ 𝓒'} {r : 𝓒 ⥤ 𝓒'} {e : F ⋙ t = s ⋙ F'}
    {e' : G ⋙ r = t ⋙ G'} {V : 𝓒} {N : 𝓑} {ε : G.obj N ⟶ V}
    (hε : ∀ Z, Function.Bijective fun f : Z ⟶ N => G.map f ≫ ε) (h' : KeepsCounits (eqToIso e') V)
    (h : KeepsCounits (eqToIso e) N) {G₁ : 𝓐 ⥤ 𝓒} (hG : F ⋙ G = G₁) {G₁' : 𝓐' ⥤ 𝓒'}
    (hG' : F' ⋙ G' = G₁') (e₁ : G₁ ⋙ r = s ⋙ G₁') : KeepsCounits (eqToIso e₁) V := by
  subst hG hG'
  refine fun M a ha Z => Eq.mp (congrArg Function.Bijective (funext fun f => ?_))
    (KeepsCounits.comp hε h' h a ha Z)
  simp [eqToHom_map]

/-- **Universal arrows from values of a composite functor**, `F (Φ M) ≅ F c ⟶ V`, are kept in
squares that keep couniversal arrows. -/
theorem bijective_of_squares {G : 𝓑 ⥤ 𝓒} {G' : 𝓑' ⥤ 𝓒'} {r : 𝓒 ⥤ 𝓒'} (θ : F ⋙ t ≅ s ⋙ F')
    {e : G ⋙ r = t ⋙ G'} {V : 𝓒} {b : 𝓑} {β : G.obj b ⟶ V}
    (hβ : ∀ N, Function.Bijective fun x : N ⟶ b => G.map x ≫ β) (h : KeepsCounits (eqToIso e) V)
    (h' : KeepsCounits θ b) {M : 𝓐} {c : 𝓑} (i : F.obj M ≅ c) {w : G.obj c ⟶ V}
    (hw : ∀ N, Function.Bijective fun x : N ⟶ M => G.map (F.map x ≫ i.hom) ≫ w) {V' : 𝓒'}
    (j : r.obj V ≅ V') (N : 𝓐') : Function.Bijective fun x : N ⟶ s.obj M =>
      G'.map (F'.map x ≫ (θ.symm.app M ≪≫ t.mapIso i).hom) ≫
        eqToHom (Functor.congr_obj e c).symm ≫ r.map w ≫ j.hom := by
  refine Eq.mp (congrArg Function.Bijective (funext fun x => ?_)) (j.homToEquiv.bijective.comp
    (KeepsCounits.comp hβ h h' (G.map i.hom ≫ w) (fun N => by simpa using hw N) N))
  have hi := Functor.congr_hom e i.hom
  simp only [Functor.comp_map] at hi
  simp [hi]

/-- Universal arrows from values of a composite functor are kept by functors that are bijective on
the arrows from these values. -/
theorem bijective_of_bijective_map {G : 𝓑 ⥤ 𝓒} {G' : 𝓑' ⥤ 𝓒'} {r : 𝓒 ⥤ 𝓒'} {F₁ : 𝓐 ⥤ 𝓑'}
    (θ : F ⋙ t ≅ F₁) (e : G ⋙ r = t ⋙ G') {V : 𝓒}
    (hr : ∀ N, Function.Bijective fun y : G.obj (F.obj N) ⟶ V => r.map y) {M : 𝓐} {c : 𝓑}
    (i : F.obj M ≅ c) {w : G.obj c ⟶ V}
    (hw : ∀ N, Function.Bijective fun x : N ⟶ M => G.map (F.map x ≫ i.hom) ≫ w) {V' : 𝓒'}
    (j : r.obj V ≅ V') (N : 𝓐) : Function.Bijective fun x : N ⟶ M =>
      G'.map (F₁.map x ≫ (θ.symm.app M ≪≫ t.mapIso i).hom) ≫
        eqToHom (Functor.congr_obj e c).symm ≫ r.map w ≫ j.hom := by
  refine Eq.mp (congrArg Function.Bijective (funext fun x => ?_)) (((G'.mapIso (θ.symm.app N) ≪≫
    eqToIso (Functor.congr_obj e (F.obj N)).symm).homCongr j.symm).symm.bijective.comp
      ((hr N).comp (hw N)))
  have hi := Functor.congr_hom e i.hom
  have hx := Functor.congr_hom e (F.map x)
  have hn := θ.inv.naturality x
  simp only [Functor.comp_map] at hi hx hn
  simp [hi, hx, Iso.homCongr, reassoc_of% hn]

/-- Equivalences reflect universal arrows from values of a composite functor. -/
theorem exists_bijective_of_equivalences [s.IsEquivalence] [t.Full] [t.Faithful] {G : 𝓑 ⥤ 𝓒}
    {G' : 𝓑' ⥤ 𝓒'} {r : 𝓒 ⥤ 𝓒'} [r.Full] [r.Faithful] (θ : F ⋙ t ≅ s ⋙ F') (e : G ⋙ r = t ⋙ G')
    {V : 𝓒} {c : 𝓑} {w : G.obj c ⟶ V} {V' : 𝓒'} (j : r.obj V ≅ V') {M' : 𝓐'}
    (i' : F'.obj M' ≅ t.obj c) (hw : ∀ N, Function.Bijective fun x : N ⟶ M' =>
      G'.map (F'.map x ≫ i'.hom) ≫ eqToHom (Functor.congr_obj e c).symm ≫ r.map w ≫ j.hom) :
    ∃ (M : 𝓐) (i : F.obj M ≅ c),
      ∀ N, Function.Bijective fun x : N ⟶ M => G.map (F.map x ≫ i.hom) ≫ w := by
  let m := s.objObjPreimageIso M'
  refine ⟨_, t.preimageIso (θ.app _ ≪≫ F'.mapIso m ≪≫ i'), fun N => ?_⟩
  have hr : Function.Bijective fun y : G.obj (F.obj N) ⟶ V => r.map y :=
    ⟨r.map_injective, r.map_surjective⟩
  refine (Function.Bijective.of_comp_iff' hr _).1 ?_
  have hs : Function.Bijective fun x : N ⟶ s.objPreimage M' => s.map x :=
    ⟨s.map_injective, s.map_surjective⟩
  let α := eqToIso (Functor.congr_obj e (F.obj N)) ≪≫ G'.mapIso (θ.app N)
  refine Eq.mp (congrArg Function.Bijective (funext fun x => ?_))
    ((α.symm.homCongr j.symm).bijective.comp ((hw _).comp (m.homToEquiv.bijective.comp hs)))
  have hx := Functor.congr_hom e (F.map x)
  have hi := Functor.congr_hom e (t.preimageIso (θ.app _ ≪≫ F'.mapIso m ≪≫ i')).hom
  have hn := congrArg G'.map (θ.hom.naturality x)
  simp only [Functor.comp_map, Functor.map_comp] at hx hi hn
  simp only [Function.comp_apply, Functor.map_comp, hx, hi]
  simp [α, Iso.homCongr, reassoc_of% hn]

end MainEquivalence
