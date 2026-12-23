import Canon.Lemmas.PDG.Derived.ModCategory

/-!
# Quasi-isomorphisms of p-DG modules

Quasi-isomorphisms are closed under composition, satisfy two out of three, include the homotopy
equivalences, and their classes form a multiplicative system of morphisms of the homotopy
category that contains the isomorphisms.
-/

noncomputable section

open CategoryTheory

namespace PDG

universe u

variable {k : Type u} [CommRing k] {p : ℕ} {δ : ℤ} {A : Alg k p δ} {M N P : Mod A}

/-- Being congruent up to homotopy over `k` is transitive along a difference. -/
theorem IsNullHomotopic.base_trans {R : Type*} [Ring R] [_root_.Module R M.carrier]
    [_root_.Module R N.carrier] {a b c : M.carrier → N.carrier}
    (h : IsNullHomotopic R (M := M) (N := N) fun m => a m - b m)
    (h' : IsNullHomotopic R (M := M) (N := N) fun m => b m - c m) :
    IsNullHomotopic R (M := M) (N := N) fun m => a m - c m :=
  (h.add h').congr fun _ => sub_add_sub_cancel _ _ _

/-- A morphism with a homotopy inverse over `k` on either side is a quasi-isomorphism. -/
theorem isQuasiIso_of_left_of_right {f : M ⟶ N} {g g' : N.carrier →ₗ[k] M.carrier}
    (hg : ∀ i, ∀ n ∈ N.grading i, g n ∈ M.grading i) (hgd : ∀ n, g (N.d n) = M.d (g n))
    (hg' : ∀ i, ∀ n ∈ N.grading i, g' n ∈ M.grading i) (hgd' : ∀ n, g' (N.d n) = M.d (g' n))
    (hl : IsNullHomotopic k (M := M) (N := M) fun m => g (f.toLinearMap m) - m)
    (hr : IsNullHomotopic k (M := N) (N := N) fun n => f.toLinearMap (g' n) - n) :
    IsQuasiIso f := by
  refine ⟨g, hg, hgd, hl, ?_⟩
  have h1 : IsNullHomotopic k (M := N) (N := M) fun n => g (f.toLinearMap (g' n)) - g' n :=
    (hl.comp_right g' hg' hgd').congr fun _ => rfl
  have h2 : IsNullHomotopic k (M := N) (N := M) fun n => g (f.toLinearMap (g' n)) - g n :=
    (hr.comp_left g hg hgd).congr fun _ => map_sub g _ _
  have h3 : IsNullHomotopic k (M := N) (N := M) fun n => g n - g' n :=
    (h1.sub h2).congr fun _ => sub_sub_sub_cancel_left _ _ _
  exact ((h3.comp_left (Mod.Hom.base f) f.map_mem f.map_d).congr fun _ => map_sub _ _ _).base_trans
    hr

/-- The identity is a quasi-isomorphism. -/
theorem isQuasiIso_id (M : Mod A) : IsQuasiIso (𝟙 M) :=
  ⟨LinearMap.id, fun _ _ h => h, fun _ => rfl,
    IsNullHomotopic.zero.congr fun _ => (sub_self _).symm,
    IsNullHomotopic.zero.congr fun _ => (sub_self _).symm⟩

/-- Quasi-isomorphisms compose. -/
theorem IsQuasiIso.comp {f : M ⟶ N} (hf : IsQuasiIso f) {g : N ⟶ P} (hg : IsQuasiIso g) :
    IsQuasiIso (f ≫ g) := by
  obtain ⟨f', hf', hfd', hfl, hfr⟩ := hf
  obtain ⟨g', hg', hgd', hgl, hgr⟩ := hg
  refine ⟨f'.comp g', fun i n hn => hf' i _ (hg' i n hn), fun n => by simp [hgd', hfd'], ?_, ?_⟩
  · refine (((hgl.comp_right (Mod.Hom.base f) f.map_mem f.map_d).comp_left f' hf' hfd').congr
      fun m => ?_).base_trans hfl
    simp
  · refine (((hfr.comp_right g' hg' hgd').comp_left (Mod.Hom.base g) g.map_mem g.map_d).congr
      fun n => ?_).base_trans hgr
    simp

/-- Two out of three: the second factor. -/
theorem IsQuasiIso.of_comp_left {f : M ⟶ N} {g : N ⟶ P} (hf : IsQuasiIso f)
    (hfg : IsQuasiIso (f ≫ g)) : IsQuasiIso g := by
  obtain ⟨f', hf', hfd', hfl, hfr⟩ := hf
  obtain ⟨e, he, hed, hel, her⟩ := hfg
  refine isQuasiIso_of_left_of_right (g := (Mod.Hom.base f).comp e) (g' := (Mod.Hom.base f).comp e)
    (fun i n hn => f.map_mem i _ (he i n hn)) (fun n => by simp [hed, f.map_d])
    (fun i n hn => f.map_mem i _ (he i n hn)) (fun n => by simp [hed, f.map_d]) ?_
    (her.congr fun n => by simp)
  set c : N.carrier →ₗ[k] N.carrier := ((Mod.Hom.base f).comp e).comp (Mod.Hom.base g)
  have hc : ∀ i, ∀ n ∈ N.grading i, c n ∈ N.grading i := fun i n hn =>
    f.map_mem i _ (he i _ (g.map_mem i n hn))
  have hcd : ∀ n, c (N.d n) = N.d (c n) := fun n => by simp [c, g.map_d, hed, f.map_d]
  have h1 : IsNullHomotopic k (M := N) (N := N) fun n => c (f.toLinearMap (f' n)) - c n :=
    (hfr.comp_left c hc hcd).congr fun _ => map_sub c _ _
  have h2 : IsNullHomotopic k (M := N) (N := N) fun n =>
      c (f.toLinearMap (f' n)) - f.toLinearMap (f' n) :=
    ((hel.comp_right f' hf' hfd').comp_left (Mod.Hom.base f) f.map_mem f.map_d).congr fun n => by
      simp [c]
  refine ((h1.neg.congr fun _ => neg_sub _ _).base_trans (h2.base_trans hfr)).congr fun n => ?_
  simp [c]

/-- A morphism with an inverse up to homotopy over the algebra is a quasi-isomorphism. -/
theorem isQuasiIso_of_homotopyInverse {f : M ⟶ N} {g : N ⟶ M}
    (hl : homotopic A (f ≫ g) (𝟙 M)) (hr : homotopic A (g ≫ f) (𝟙 N)) : IsQuasiIso f :=
  ⟨Mod.Hom.base g, g.map_mem, g.map_d, (IsNullHomotopic.base hl).congr fun _ => rfl,
    (IsNullHomotopic.base hr).congr fun _ => rfl⟩

instance : (quasiIso A).IsMultiplicative where
  id_mem X := ⟨𝟙 X.as, isQuasiIso_id _, (toHomotopy A).map_id _⟩
  comp_mem φ ψ := by
    rintro ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨f ≫ g, hf.comp hg, (toHomotopy A).map_comp _ _⟩

/-- The isomorphisms of the homotopy category are quasi-isomorphisms. -/
theorem isomorphisms_le_quasiIso :
    MorphismProperty.isomorphisms (HomotopyCategory A) ≤ quasiIso A := by
  intro X Y φ (hφ : IsIso φ)
  obtain ⟨f, hf⟩ := (toHomotopy A).map_surjective φ
  obtain ⟨g, hg⟩ := (toHomotopy A).map_surjective (@inv _ _ _ _ φ hφ)
  refine ⟨f, isQuasiIso_of_homotopyInverse (g := g) ?_ ?_, hf⟩
  · exact (functor_map_eq_iff _ _).1 (((toHomotopy A).map_comp f g).trans
      ((congrArg₂ CategoryStruct.comp hf hg).trans ((@IsIso.hom_inv_id _ _ _ _ φ hφ).trans
        ((toHomotopy A).map_id X.as).symm)))
  · exact (functor_map_eq_iff _ _).1 (((toHomotopy A).map_comp g f).trans
      ((congrArg₂ CategoryStruct.comp hg hf).trans ((@IsIso.inv_hom_id _ _ _ _ φ hφ).trans
        ((toHomotopy A).map_id Y.as).symm)))

instance : (quasiIso A).RespectsIso where
  precomp _ hφ _ hψ :=
    (quasiIso A).comp_mem _ _ (isomorphisms_le_quasiIso _ hφ) hψ
  postcomp _ hφ _ hψ :=
    (quasiIso A).comp_mem _ _ hψ (isomorphisms_le_quasiIso _ hφ)

end PDG
